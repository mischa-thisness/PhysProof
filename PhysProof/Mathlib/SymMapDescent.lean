import PhysProof.Mathlib.IteratedTensor
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! SymMap Descent (injective) — Linear inverse to elemMap: ⨂[ℂ] (Fin n), h →ₗ IterTensor ℂ h n. -/

noncomputable section

open scoped TensorProduct

namespace PhysProof

universe u_𝕜 u_h

variable (𝕜 : Type u_𝕜) [RCLike 𝕜]
variable (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]

noncomputable def prependMulti (n : ℕ) (v : h) :
    MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n => h) (⨂[𝕜] (_ : Fin (n + 1)), h) :=
  MultilinearMap.curryLeft
    (M := fun _ : Fin (n + 1) => h)
    (PiTensorProduct.tprod 𝕜) v

@[simp]
theorem prependMulti_apply (n : ℕ) (v : h) (g : Fin n → h) :
    prependMulti 𝕜 h n v g =
      PiTensorProduct.tprod 𝕜
        (s := fun _ : Fin (n + 1) => h) (Fin.cons v g) := by
  unfold prependMulti
  rfl

noncomputable def prepend (n : ℕ) (v : h) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] (⨂[𝕜] (_ : Fin (n + 1)), h) :=
  PiTensorProduct.lift (prependMulti 𝕜 h n v)

@[simp]
theorem prepend_tprod (n : ℕ) (v : h) (g : Fin n → h) :
    prepend 𝕜 h n v (PiTensorProduct.tprod 𝕜 g) =
      PiTensorProduct.tprod 𝕜
        (s := fun _ : Fin (n + 1) => h) (Fin.cons v g) := by
  unfold prepend
  rw [PiTensorProduct.lift.tprod, prependMulti_apply]

noncomputable def prependLinear (n : ℕ) :
    h →ₗ[𝕜]
      ((⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] (⨂[𝕜] (_ : Fin (n + 1)), h)) :=
  (PiTensorProduct.lift.toLinearMap : _ →ₗ[𝕜] _).comp
    (MultilinearMap.curryLeft (PiTensorProduct.tprod 𝕜
      (s := fun _ : Fin (n + 1) => h)))

@[simp]
theorem prependLinear_apply (n : ℕ) (v : h) :
    prependLinear 𝕜 h n v = prepend 𝕜 h n v := by
  unfold prependLinear prepend prependMulti
  rfl

noncomputable def piTensorOfIter :
    ∀ (n : ℕ), IterTensor 𝕜 h n →ₗ[𝕜] (⨂[𝕜] (_ : Fin n), h)
  | 0 =>
    { toFun := fun (c : ULift.{u_h} 𝕜) =>
        c.down • PiTensorProduct.tprod 𝕜 (Fin.elim0 : Fin 0 → h)
      map_add' := fun a b => by
        change (a.down + b.down) • _ = _
        rw [add_smul]
      map_smul' := fun r a => by
        change ((r • a).down) • _ = r • (a.down • _)
        rw [smul_smul]
        rfl }
  | n + 1 =>
    letI : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    letI : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    let prev := piTensorOfIter n
    let blin : h →ₗ[𝕜] ((IterTensor 𝕜 h n) →ₗ[𝕜] (⨂[𝕜] (_ : Fin (n + 1)), h)) :=
      ((LinearMap.llcomp 𝕜 _ _ _).flip prev).comp (prependLinear 𝕜 h n)
    show (h ⊗[𝕜] IterTensor 𝕜 h n) →ₗ[𝕜] (⨂[𝕜] (_ : Fin (n + 1)), h) from
      TensorProduct.lift blin

@[simp]
theorem piTensorOfIter_zero (c : ULift.{u_h} 𝕜) :
    piTensorOfIter 𝕜 h 0 c =
      c.down • PiTensorProduct.tprod 𝕜 (Fin.elim0 : Fin 0 → h) :=
  rfl

@[simp]
theorem piTensorOfIter_succ_tmul (n : ℕ) (v : h) (w : IterTensor 𝕜 h n) :
    piTensorOfIter 𝕜 h (n + 1)
        (show h ⊗[𝕜] IterTensor 𝕜 h n from v ⊗ₜ[𝕜] w) =
      prepend 𝕜 h n v (piTensorOfIter 𝕜 h n w) := by
  show (TensorProduct.lift
          (((LinearMap.llcomp 𝕜 (IterTensor 𝕜 h n) _ _).flip
              (piTensorOfIter 𝕜 h n)).comp (prependLinear 𝕜 h n)))
        (v ⊗ₜ[𝕜] w) =
      prepend 𝕜 h n v (piTensorOfIter 𝕜 h n w)
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
             LinearMap.llcomp_apply, prependLinear_apply]

theorem piTensorOfIter_elemTensor :
    ∀ (n : ℕ) (f : Fin n → h),
      piTensorOfIter 𝕜 h n (elemTensor 𝕜 h n f) = PiTensorProduct.tprod 𝕜 f
  | 0, f => by
    change piTensorOfIter 𝕜 h 0 (ULift.up (1 : 𝕜)) = _
    simp only [piTensorOfIter_zero, ULift.down_up, one_smul]
    congr
    funext i
    exact Fin.elim0 i
  | n + 1, f => by
    letI : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    letI : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    change piTensorOfIter 𝕜 h (n + 1)
        (show h ⊗[𝕜] IterTensor 𝕜 h n from
          f 0 ⊗ₜ[𝕜] elemTensor 𝕜 h n (Fin.tail f)) = _
    rw [piTensorOfIter_succ_tmul]
    rw [piTensorOfIter_elemTensor n (Fin.tail f)]
    rw [prepend_tprod]
    congr
    exact Fin.cons_self_tail f

theorem piTensorOfIter_comp_elemMap (n : ℕ) :
    (piTensorOfIter 𝕜 h n).comp (elemMap 𝕜 h n) = LinearMap.id := by
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
             Function.comp_apply, elemMap_tprod, piTensorOfIter_elemTensor,
             LinearMap.id_coe, id_eq]

theorem piTensorOfIter_elemMap (n : ℕ) (a : ⨂[𝕜] (_ : Fin n), h) :
    piTensorOfIter 𝕜 h n (elemMap 𝕜 h n a) = a := by
  have h := piTensorOfIter_comp_elemMap 𝕜 h n
  exact LinearMap.congr_fun h a

theorem elemMap_injective (n : ℕ) :
    Function.Injective (elemMap 𝕜 h n) := by
  refine Function.LeftInverse.injective (g := piTensorOfIter 𝕜 h n) ?_
  intro a
  exact piTensorOfIter_elemMap 𝕜 h n a

noncomputable def avgPiTensor (n : ℕ) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] (⨂[𝕜] (_ : Fin n), h) :=
  ∑ σ : Equiv.Perm (Fin n),
    (PiTensorProduct.reindex 𝕜 (s := fun _ : Fin n => h) σ.symm).toLinearMap

theorem avgPiTensor_tprod (n : ℕ) (f : Fin n → h) :
    avgPiTensor 𝕜 h n (PiTensorProduct.tprod 𝕜 f) =
      ∑ σ : Equiv.Perm (Fin n),
        PiTensorProduct.tprod 𝕜 (fun i => f (σ i)) := by
  unfold avgPiTensor
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearEquiv.coe_coe,
             PiTensorProduct.reindex_tprod, Equiv.symm_symm]

theorem symMap_eq_elemMap_comp_avg (n : ℕ) :
    symMap 𝕜 h n =
      (elemMap 𝕜 h n).comp (avgPiTensor 𝕜 h n) := by
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
             Function.comp_apply, avgPiTensor_tprod, map_sum]
  unfold symMap
  rw [PiTensorProduct.lift.tprod]
  unfold symTensorMulti
  rw [MultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, elemTensorMulti_apply, elemMap_tprod]

theorem symMap_eq_elemMap_avg (n : ℕ) (a : ⨂[𝕜] (_ : Fin n), h) :
    symMap 𝕜 h n a = elemMap 𝕜 h n (avgPiTensor 𝕜 h n a) := by
  have h := symMap_eq_elemMap_comp_avg 𝕜 h n
  exact LinearMap.congr_fun h a

theorem mk_avg_complex (Hℂ : Type u_h) [NormedAddCommGroup Hℂ]
    [InnerProductSpace ℂ Hℂ] (n : ℕ) (a : ⨂[ℂ] (_ : Fin n), Hℂ) :
    SymmetricPower.mk ℂ (Fin n) Hℂ (avgPiTensor ℂ Hℂ n a) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
        SymmetricPower.mk ℂ (Fin n) Hℂ a := by
  refine a.induction_on' ?_ ?_
  · intro c f
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
    rw [map_smul, avgPiTensor_tprod, map_smul]
    rw [map_sum]
    have key : ∀ σ : Equiv.Perm (Fin n),
        SymmetricPower.mk ℂ (Fin n) Hℂ
          (PiTensorProduct.tprod ℂ (fun i => f (σ i))) =
        SymmetricPower.mk ℂ (Fin n) Hℂ
          (PiTensorProduct.tprod ℂ f) := by
      intro σ
      exact SymmetricPower.tprod_equiv σ f
    rw [Finset.sum_congr rfl (fun σ _ => key σ)]
    rw [Finset.sum_const, Finset.card_univ]
    rw [map_smul]
    rw [show ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) •
          SymmetricPower.mk ℂ (Fin n) Hℂ (PiTensorProduct.tprod ℂ f)) =
        ((Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
          SymmetricPower.mk ℂ (Fin n) Hℂ (PiTensorProduct.tprod ℂ f))
        from (Nat.cast_smul_eq_nsmul ℂ _ _).symm]
    rw [smul_comm c]
  · intro x y ihx ihy
    rw [map_add, map_add, ihx, ihy, map_add, smul_add]

theorem symMap_descent_injective_thm (Hℂ : Type u_h) [NormedAddCommGroup Hℂ]
    [InnerProductSpace ℂ Hℂ] (n : ℕ) (a : ⨂[ℂ] (_ : Fin n), Hℂ) :
    PhysProof.symMap ℂ Hℂ n a = 0 →
    SymmetricPower.mk ℂ (Fin n) Hℂ a = 0 := by
  intro hsymMap
  rw [symMap_eq_elemMap_avg] at hsymMap
  have hAvgEq : avgPiTensor ℂ Hℂ n a = 0 := by
    have hinj := elemMap_injective ℂ Hℂ n
    have h0 : elemMap ℂ Hℂ n (0 : ⨂[ℂ] (_ : Fin n), Hℂ) = 0 := map_zero _
    exact hinj (by rw [hsymMap, h0])
  have hmkAvg : SymmetricPower.mk ℂ (Fin n) Hℂ (avgPiTensor ℂ Hℂ n a) = 0 := by
    rw [hAvgEq]
    exact map_zero _
  rw [mk_avg_complex] at hmkAvg
  have hN_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp Fintype.card_pos
  exact (smul_eq_zero.mp hmkAvg).resolve_left hN_ne

theorem symMap_descent_injective_addCon (Hℂ : Type u_h) [NormedAddCommGroup Hℂ]
    [InnerProductSpace ℂ Hℂ] (n : ℕ) (a : ⨂[ℂ] (_ : Fin n), Hℂ) :
    PhysProof.symMap ℂ Hℂ n a = 0 →
    ((addConGen (SymmetricPower.Rel ℂ (Fin n) Hℂ)).mk' a :
        Sym[ℂ] (Fin n) Hℂ) = 0 :=
  symMap_descent_injective_thm Hℂ n a

end PhysProof
