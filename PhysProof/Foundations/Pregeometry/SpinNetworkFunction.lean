import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import PhysProof.Util.AssertPureKernel

/-! Spin Network Functions — Contracts representation matrices of edge holonomies with one tensor per vertex. If every vertex tensor is an intertwiner, the function is gauge invariant. Example: one loop gives the trace of the holonomy. -/

open scoped BigOperators

namespace PhysProof.Pregeometry.SpinNetworkFunction

variable {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Group G]
  (src tgt : E → V) (d : E → ℕ) (ρ : ∀ e, G →* Matrix (Fin (d e)) (Fin (d e)) ℂ)

abbrev OutIndex (v : V) : Type _ := ∀ e : {e : E // src e = v}, Fin (d e)

abbrev InIndex (v : V) : Type _ := ∀ e : {e : E // tgt e = v}, Fin (d e)

abbrev VertexTensor (v : V) : Type _ := OutIndex src d v → InIndex tgt d v → ℂ

def IsIntertwiner (v : V) (ι : VertexTensor src tgt d v) : Prop :=
  ∀ (g : G) (a' : OutIndex src d v) (b' : InIndex tgt d v),
    ∑ a : OutIndex src d v, ∑ b : InIndex tgt d v,
      (∏ e : {e : E // src e = v}, ρ e g (a e) (a' e)) *
        (∏ e : {e : E // tgt e = v}, ρ e g⁻¹ (b' e) (b e)) * ι a b = ι a' b'

def spinNetworkFunction (ι : ∀ v, VertexTensor src tgt d v) (h : E → G) : ℂ :=
  ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
    (∏ e, ρ e (h e) (a e) (b e)) * ∏ v, ι v (fun e => a e) (fun e => b e)

def gaugeTransform (g : V → G) (h : E → G) : E → G :=
  fun e => g (src e) * h e * (g (tgt e))⁻¹

private lemma prod_univ_sum_univ {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] (f : ∀ i, κ i → ℂ) :
    ∏ i, ∑ j : κ i, f i j = ∑ x : ∀ i, κ i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum (fun i => (Finset.univ : Finset (κ i))) f, Fintype.piFinset_univ]

private def piFiberEquiv {E V : Type*} (f : E → V) (d : E → ℕ) :
    (∀ e : E, Fin (d e)) ≃ (∀ v : V, ∀ e : {e : E // f e = v}, Fin (d e)) where
  toFun a _ e := a e
  invFun A e := A (f e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv A := by
    funext v e
    obtain ⟨x, rfl⟩ := e
    rfl

omit [Fintype E] [DecidableEq E] in
private lemma rep_gauge_apply (e : E) (g_s h_e g_t : G) (a b : Fin (d e)) :
    ρ e (g_s * h_e * g_t⁻¹) a b =
      ∑ a' : Fin (d e), ∑ b' : Fin (d e),
        ρ e g_s a a' * ρ e h_e a' b' * ρ e g_t⁻¹ b' b := by
  rw [map_mul, map_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma sum_four_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_intertwiner_eq_prod (ι : ∀ v, VertexTensor src tgt d v)
    (hι : ∀ v, IsIntertwiner src tgt d ρ v (ι v)) (g : V → G) (a' b' : ∀ e, Fin (d e)) :
    ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
      (∏ e, ρ e (g (src e)) (a e) (a' e)) *
        (∏ e, ρ e (g (tgt e))⁻¹ (b' e) (b e)) *
        (∏ v, ι v (fun e => a e) (fun e => b e)) =
      ∏ v, ι v (fun e => a' e) (fun e => b' e) := by
  let F : ∀ v, OutIndex src d v → InIndex tgt d v → ℂ :=
    fun v av bv =>
      (∏ e : {e : E // src e = v}, ρ e (g v) (av e) (a' e)) *
        (∏ e : {e : E // tgt e = v}, ρ e (g v)⁻¹ (b' e) (bv e)) *
        ι v av bv
  calc
    ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
        (∏ e, ρ e (g (src e)) (a e) (a' e)) *
          (∏ e, ρ e (g (tgt e))⁻¹ (b' e) (b e)) *
          (∏ v, ι v (fun e => a e) (fun e => b e))
      = ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
          ∏ v, F v (fun e => a e) (fun e => b e) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hsrc :
            (∏ e, ρ e (g (src e)) (a e) (a' e)) =
              ∏ v, ∏ e : {e : E // src e = v}, ρ e (g v) (a e) (a' e) := by
          rw [← Fintype.prod_fiberwise src (fun e => ρ e (g (src e)) (a e) (a' e))]
          refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e _ => ?_
          rw [e.2]
        have htgt :
            (∏ e, ρ e (g (tgt e))⁻¹ (b' e) (b e)) =
              ∏ v, ∏ e : {e : E // tgt e = v}, ρ e (g v)⁻¹ (b' e) (b e) := by
          rw [← Fintype.prod_fiberwise tgt (fun e => ρ e (g (tgt e))⁻¹ (b' e) (b e))]
          refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e _ => ?_
          rw [e.2]
        rw [hsrc, htgt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = ∑ A : ∀ v, OutIndex src d v, ∑ b : ∀ e, Fin (d e),
          ∏ v, F v (A v) (fun e => b e) := by
        exact Fintype.sum_equiv (piFiberEquiv src d) _ _ fun _ => rfl
    _ = ∑ A : ∀ v, OutIndex src d v, ∑ B : ∀ v, InIndex tgt d v,
          ∏ v, F v (A v) (B v) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Fintype.sum_equiv (piFiberEquiv tgt d) _ _ fun _ => rfl
    _ = ∑ A : ∀ v, OutIndex src d v, ∏ v, ∑ bv : InIndex tgt d v, F v (A v) bv := by
        refine Finset.sum_congr rfl fun A _ => ?_
        exact (prod_univ_sum_univ (fun v bv => F v (A v) bv)).symm
    _ = ∏ v, ∑ av : OutIndex src d v, ∑ bv : InIndex tgt d v, F v av bv := by
        exact (prod_univ_sum_univ (fun v av => ∑ bv : InIndex tgt d v, F v av bv)).symm
    _ = ∏ v, ι v (fun e => a' e) (fun e => b' e) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        exact hι v (g v) (fun e => a' e) (fun e => b' e)

theorem spinNetworkFunction_gaugeTransform (ι : ∀ v, VertexTensor src tgt d v)
    (hι : ∀ v, IsIntertwiner src tgt d ρ v (ι v)) (g : V → G) (h : E → G) :
    spinNetworkFunction src tgt d ρ ι (gaugeTransform src tgt g h) =
      spinNetworkFunction src tgt d ρ ι h := by
  unfold spinNetworkFunction gaugeTransform
  calc
    ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
        (∏ e, ρ e (g (src e) * h e * (g (tgt e))⁻¹) (a e) (b e)) *
          ∏ v, ι v (fun e => a e) (fun e => b e)
      = ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
          ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
            (∏ e, ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) (b' e) *
              ρ e (g (tgt e))⁻¹ (b' e) (b e)) *
              ∏ v, ι v (fun e => a e) (fun e => b e) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hprod :
            (∏ e, ρ e (g (src e) * h e * (g (tgt e))⁻¹) (a e) (b e)) =
              ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
                ∏ e, ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) (b' e) *
                  ρ e (g (tgt e))⁻¹ (b' e) (b e) := by
          calc
            (∏ e, ρ e (g (src e) * h e * (g (tgt e))⁻¹) (a e) (b e))
              = ∏ e, ∑ a' : Fin (d e), ∑ b' : Fin (d e),
                  ρ e (g (src e)) (a e) a' * ρ e (h e) a' b' *
                    ρ e (g (tgt e))⁻¹ b' (b e) := by
                refine Finset.prod_congr rfl fun e _ => ?_
                exact rep_gauge_apply d ρ e (g (src e)) (h e) (g (tgt e)) (a e) (b e)
            _ = ∑ a' : ∀ e, Fin (d e), ∏ e, ∑ b' : Fin (d e),
                  ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) b' *
                    ρ e (g (tgt e))⁻¹ b' (b e) := by
                exact prod_univ_sum_univ (fun e a' =>
                  ∑ b' : Fin (d e),
                    ρ e (g (src e)) (a e) a' * ρ e (h e) a' b' *
                      ρ e (g (tgt e))⁻¹ b' (b e))
            _ = ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
                  ∏ e, ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) (b' e) *
                    ρ e (g (tgt e))⁻¹ (b' e) (b e) := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                exact prod_univ_sum_univ (fun e b' =>
                  ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) b' *
                    ρ e (g (tgt e))⁻¹ b' (b e))
        rw [hprod, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
          ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
            (∏ e, ρ e (g (src e)) (a e) (a' e) * ρ e (h e) (a' e) (b' e) *
              ρ e (g (tgt e))⁻¹ (b' e) (b e)) *
              ∏ v, ι v (fun e => a e) (fun e => b e) := by
        exact sum_four_comm _
    _ = ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
          (∏ e, ρ e (h e) (a' e) (b' e)) *
            ∑ a : ∀ e, Fin (d e), ∑ b : ∀ e, Fin (d e),
              (∏ e, ρ e (g (src e)) (a e) (a' e)) *
                (∏ e, ρ e (g (tgt e))⁻¹ (b' e) (b e)) *
                ∏ v, ι v (fun e => a e) (fun e => b e) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = ∑ a' : ∀ e, Fin (d e), ∑ b' : ∀ e, Fin (d e),
          (∏ e, ρ e (h e) (a' e) (b' e)) *
            ∏ v, ι v (fun e => a' e) (fun e => b' e) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [sum_intertwiner_eq_prod src tgt d ρ ι hι g a' b']

def loopTensor (n : ℕ) (v : Unit) :
    VertexTensor (E := Unit) (fun _ => ()) (fun _ => ()) (fun _ => n) v :=
  fun a b => if a ⟨(), rfl⟩ = b ⟨(), rfl⟩ then 1 else 0

private def loopIndexEquiv (n : ℕ) :
    (∀ _ : {e : Unit // () = ()}, Fin n) ≃ Fin n where
  toFun f := f ⟨(), rfl⟩
  invFun i _ := i
  left_inv f := by
    funext e
    obtain ⟨⟨⟩, _⟩ := e
    rfl
  right_inv _ := rfl

private def unitFunEquiv (n : ℕ) : (Unit → Fin n) ≃ Fin n where
  toFun f := f ()
  invFun i _ := i
  left_inv f := by
    funext ⟨⟩
    rfl
  right_inv _ := rfl

theorem loopTensor_isIntertwiner (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℂ) (v : Unit) :
    IsIntertwiner (E := Unit) (fun _ => ()) (fun _ => ()) (fun _ => n) (fun _ => σ) v
      (loopTensor n v) := by
  cases v
  intro g a' b'
  have h1 : ∀ (a : OutIndex (E := Unit) (fun _ => ()) (fun _ => n) ())
      (b : InIndex (E := Unit) (fun _ => ()) (fun _ => n) ()),
      (∏ e : {e : Unit // () = ()}, σ g (a e) (a' e)) *
        (∏ e : {e : Unit // () = ()}, σ g⁻¹ (b' e) (b e)) *
        loopTensor n () a b =
      σ g (a ⟨(), rfl⟩) (a' ⟨(), rfl⟩) * σ g⁻¹ (b' ⟨(), rfl⟩) (b ⟨(), rfl⟩) *
        (if a ⟨(), rfl⟩ = b ⟨(), rfl⟩ then 1 else 0) := by
    intro a b
    rw [Fintype.prod_subsingleton _ (⟨(), rfl⟩ : {e : Unit // () = ()}),
      Fintype.prod_subsingleton _ (⟨(), rfl⟩ : {e : Unit // () = ()})]
    rfl
  calc
    ∑ a : OutIndex (E := Unit) (fun _ => ()) (fun _ => n) (),
        ∑ b : InIndex (E := Unit) (fun _ => ()) (fun _ => n) (),
          (∏ e : {e : Unit // () = ()}, σ g (a e) (a' e)) *
            (∏ e : {e : Unit // () = ()}, σ g⁻¹ (b' e) (b e)) *
            loopTensor n () a b
      = ∑ a : OutIndex (E := Unit) (fun _ => ()) (fun _ => n) (),
          ∑ b : InIndex (E := Unit) (fun _ => ()) (fun _ => n) (),
            σ g (a ⟨(), rfl⟩) (a' ⟨(), rfl⟩) * σ g⁻¹ (b' ⟨(), rfl⟩) (b ⟨(), rfl⟩) *
              (if a ⟨(), rfl⟩ = b ⟨(), rfl⟩ then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = ∑ i : Fin n,
          ∑ b : InIndex (E := Unit) (fun _ => ()) (fun _ => n) (),
            σ g i (a' ⟨(), rfl⟩) * σ g⁻¹ (b' ⟨(), rfl⟩) (b ⟨(), rfl⟩) *
              (if i = b ⟨(), rfl⟩ then 1 else 0) := by
        exact Fintype.sum_equiv (loopIndexEquiv n) _ _ fun _ => rfl
    _ = ∑ i : Fin n, ∑ j : Fin n,
          σ g i (a' ⟨(), rfl⟩) * σ g⁻¹ (b' ⟨(), rfl⟩) j * (if i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Fintype.sum_equiv (loopIndexEquiv n) _ _ fun _ => rfl
    _ = ∑ i : Fin n, σ g⁻¹ (b' ⟨(), rfl⟩) i * σ g i (a' ⟨(), rfl⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul_boole Finset.univ
          (fun j => σ g i (a' ⟨(), rfl⟩) * σ g⁻¹ (b' ⟨(), rfl⟩) j) i]
        simp only [Finset.mem_univ, ite_true]
        exact mul_comm _ _
    _ = (σ g⁻¹ * σ g) (b' ⟨(), rfl⟩) (a' ⟨(), rfl⟩) := by
        rw [Matrix.mul_apply]
    _ = (1 : Matrix (Fin n) (Fin n) ℂ) (b' ⟨(), rfl⟩) (a' ⟨(), rfl⟩) := by
        rw [← map_mul, inv_mul_cancel, map_one]
    _ = loopTensor n () a' b' := by
        rw [Matrix.one_apply, loopTensor]
        by_cases h : a' ⟨(), rfl⟩ = b' ⟨(), rfl⟩
        · simp [h]
        · simp [h, Ne.symm h]

theorem spinNetworkFunction_loop (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℂ) (h : Unit → G) :
    spinNetworkFunction (E := Unit) (fun _ => ()) (fun _ => ()) (fun _ => n) (fun _ => σ)
      (loopTensor n) h = (σ (h ())).trace := by
  unfold spinNetworkFunction
  calc
    ∑ a : ∀ _ : Unit, Fin n, ∑ b : ∀ _ : Unit, Fin n,
        (∏ e : Unit, σ (h e) (a e) (b e)) *
          ∏ v : Unit, loopTensor n v (fun e => a e) (fun e => b e)
      = ∑ a : ∀ _ : Unit, Fin n, ∑ b : ∀ _ : Unit, Fin n,
          σ (h ()) (a ()) (b ()) * (if a () = b () then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.prod_subsingleton _ (), Fintype.prod_subsingleton _ ()]
        rfl
    _ = ∑ i : Fin n, ∑ b : ∀ _ : Unit, Fin n,
          σ (h ()) i (b ()) * (if i = b () then 1 else 0) := by
        exact Fintype.sum_equiv (unitFunEquiv n) _ _ fun _ => rfl
    _ = ∑ i : Fin n, ∑ j : Fin n,
          σ (h ()) i j * (if i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Fintype.sum_equiv (unitFunEquiv n) _ _ fun _ => rfl
    _ = ∑ i : Fin n, σ (h ()) i i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul_boole Finset.univ (fun j => σ (h ()) i j) i]
        simp only [Finset.mem_univ, ite_true]
    _ = (σ (h ())).trace := rfl

end PhysProof.Pregeometry.SpinNetworkFunction

assert_pure_kernel PhysProof.Pregeometry.SpinNetworkFunction.spinNetworkFunction_gaugeTransform
assert_pure_kernel PhysProof.Pregeometry.SpinNetworkFunction.loopTensor_isIntertwiner
assert_pure_kernel PhysProof.Pregeometry.SpinNetworkFunction.spinNetworkFunction_loop
