import PhysProof.Physics.QFT.PCT.JostReflection
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Operator.Extend

/-! Antiunitary Reflection Operator — Spin and statistics fix the action of a full turn, and the reflected correlations then define an antiunitary involution on the Hilbert space. -/

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap OSSchwartz Sys
open GNS hiding Pt

def neg1 : 𝓢(Pt, ℂ) →L[ℂ] 𝓢(Pt, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

theorem neg1_apply (f : 𝓢(Pt, ℂ)) (x : Pt) : neg1 f x = f (-x) := rfl

theorem conj_apply (f : 𝓢(Pt, ℂ)) (x : Pt) : f.conj x = conj (f x) := rfl

theorem conj_conj' (f : 𝓢(Pt, ℂ)) : f.conj.conj = f :=
  SchwartzMap.ext fun x => Complex.conj_conj (f x)

theorem actOne_inv (g : PoincareCover) (f : 𝓢(Pt, ℂ)) : actOne g (actOne g⁻¹ f) = f :=
  SchwartzMap.ext fun x => by
    rw [actOne_apply, actOne_apply, ← actPt_mul, mul_inv_cancel, actPt_one]

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem conj_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun s : ℂ => (starRingEnd ℂ) (g ((starRingEnd ℂ) s)) := by
  intro s
  have h := (hg ((starRingEnd ℂ) s)).conj_conj
  rwa [Complex.conj_conj] at h

theorem conj_sum_diff {ι : Type*} [Fintype ι] (g : ι → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (c : ι → ℂ) : Differentiable ℂ fun s : ℂ =>
      ∑ j, (starRingEnd ℂ) (g j ((starRingEnd ℂ) s)) * c j :=
  Differentiable.fun_sum fun j _ => (conj_diff (hg j)).mul_const (c j)

namespace Sys

variable (S : Sys ι H)

theorem ext_dom {x y : S.D} (h : ∀ ψ : S.D, ⟪(ψ : H), x⟫_ℂ = ⟪(ψ : H), y⟫_ℂ) : x = y := by
  have h1 := h (x - y)
  rw [← sub_eq_zero, ← inner_sub_right] at h1
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp h1))

theorem ext_vec {v w : Vec ι} (h : ∀ f χ, S.φ v f χ = S.φ w f χ) : v = w := by
  refine sub_eq_zero.mp (S.inj _ ?_)
  rw [map_sub, sub_eq_zero]
  exact LinearMap.ext fun f => LinearMap.ext fun χ => h f χ

theorem star_rho (A : SL2C) (v : Vec ι) : S.star (S.ρ A v) = S.ρ A (S.star v) := by
  let g : PoincareCover := lz A
  refine S.ext_vec fun f χ => S.ext_dom fun ψ => ?_
  have hU : ∀ x : S.D, ∃ y : S.D, (⟨S.U g y, S.mem g y⟩ : S.D) = x := fun x =>
    ⟨⟨S.U g⁻¹ x, S.mem _ x⟩, Subtype.ext (by
      show (S.U g * S.U g⁻¹) (x : H) = x
      rw [← S.U_mul, mul_inv_cancel, S.U_one]
      rfl)⟩
  obtain ⟨χ, rfl⟩ := hU χ
  obtain ⟨ψ, rfl⟩ := hU ψ
  have h1 := S.adj (S.ρ A v) f.conj ⟨S.U g ψ, S.mem g ψ⟩ ⟨S.U g χ, S.mem g χ⟩
  rw [conj_conj'] at h1
  rw [← h1]
  have h2 := S.cov g v (actOne g⁻¹ f.conj) ψ
  have h3 := S.cov g (S.star v) (actOne g⁻¹ f) χ
  rw [actOne_inv] at h2 h3
  refine (congrArg (⟪·, S.U g χ⟫_ℂ) h2.symm).trans (Eq.trans ?_ (congrArg (⟪S.U g ψ, ·⟫_ℂ) h3))
  have h4 : (actOne g⁻¹ f.conj).conj = actOne g⁻¹ f :=
    SchwartzMap.ext fun x => Complex.conj_conj (f _)
  rw [S.unitary, S.unitary, S.adj, h4]

theorem star_expand [DecidableEq ι] (w : Vec ι) (k : ι) :
    S.star w k = ∑ j, conj (w j) * S.star (Pi.single j 1) k := by
  have h : w = ∑ j, w j • (Pi.single j 1 : Vec ι) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (congrArg (fun u => S.star u k) h).trans ?_
  show S.star (∑ j, w j • (Pi.single j 1 : Vec ι)) k = _
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smulₛₗ]; rfl

theorem b_coord_diff (w : Vec ι) (j : ι) : Differentiable ℂ fun s => S.b s w j :=
  differentiable_pi.mp (S.b_diff.clm_apply (differentiable_const w)) j

theorem star_b_diff (v : Vec ι) (k : ι) : Differentiable ℂ fun s => S.star (S.b (conj s) v) k := by
  classical
  have h : (fun s => S.star (S.b (conj s) v) k) =
      fun s => ∑ j, conj (S.b (conj s) v j) * S.star (Pi.single j 1) k :=
    funext fun s => S.star_expand _ k
  exact h ▸ conj_sum_diff (fun j s => S.b s v j) (S.b_coord_diff v) _

theorem star_b (s : ℂ) (v : Vec ι) : S.star (S.b s v) = S.b (conj s) (S.star v) := by
  funext k
  have h := congrFun (eq_of_eq_on_real (S.star_b_diff v k) (S.b_coord_diff (S.star v) k)
    fun t => by rw [Complex.conj_ofReal, S.b_real, star_rho]) (conj s)
  rw [Complex.conj_conj] at h
  exact h

theorem center_b (s : ℂ) (v : Vec ι) : S.ρ (-1) (S.b s v) = S.b s (S.ρ (-1) v) := by
  rw [← boost_two_pi S.b_diff S.b_real, b_add, b_add, add_comm]

theorem center_rho (A : SL2C) (v : Vec ι) : S.ρ (-1) (S.ρ A v) = S.ρ A (S.ρ (-1) v) := by
  have h : S.ρ (-1) * S.ρ A = S.ρ A * S.ρ (-1) := by
    rw [← map_mul, ← map_mul, neg_one_mul, mul_neg_one]
  exact congrArg (fun B : Op ι => B v) h

theorem b_pi (v : Vec ι) :
    S.b (Real.pi * Complex.I) v = S.b (-(Real.pi * Complex.I)) (S.ρ (-1) v) := by
  rw [← boost_two_pi S.b_diff S.b_real, b_add]
  congr 2
  ring

theorem star_turn (v : Vec ι) : S.star (S.turn v) = S.turn (S.ρ (-1) (S.star v)) := by
  have h : conj (-(Real.pi * Complex.I) : ℂ) = Real.pi * Complex.I := by simp
  rw [turn, star_rho, star_b, h, b_pi, turn]

theorem inner_run (l : List (Vec ι × 𝓢(Pt, ℂ))) (x y : S.D) : ⟪(S.run l y : H), x⟫_ℂ =
    ⟪(y : H), S.run (l.map fun p => (S.star p.1, p.2.conj)).reverse x⟫_ℂ := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    rw [run_cons, S.adj, ih, List.map_cons, List.reverse_cons, run_append]
    rfl

theorem run_refl (l : List (Vec ι × 𝓢(Pt, ℂ))) : ⟪(S.Ω : H), S.run l S.Ω⟫_ℂ =
    ⟪(S.Ω : H), S.run (l.map fun p => (S.turn p.1, neg1 p.2)).reverse S.Ω⟫_ℂ := by
  have h := S.W_refl l.length (fun i => (l.get i).1) (SchwartzMap.productTensor fun i => (l.get i).2)
  have h1 : reflTest l.length (SchwartzMap.productTensor fun i => (l.get i).2) =
      SchwartzMap.productTensor fun i => neg1 (l.get (Fin.rev i)).2 := SchwartzMap.ext fun x => by
    rw [reflTest_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply,
      ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg1_apply]
    refine congrArg _ (funext fun μ => ?_)
    rw [reflMap_apply, Fin.revPerm_apply, Fin.rev_rev]
    rfl
  rw [h1, W_prod, W_prod, wd, wd] at h
  have h2 : (List.ofFn fun i => ((l.get i).1, (l.get i).2)) = l := List.ofFn_get l
  have h3 : (List.ofFn fun i => (S.turn (l.get (Fin.rev i)).1, neg1 (l.get (Fin.rev i)).2)) =
      (l.map fun p => (S.turn p.1, neg1 p.2)).reverse := by
    refine List.ext_getElem (by simp) fun i h4 h5 => ?_
    simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
  rw [h2, h3] at h
  exact h

theorem odd_vacuum {v : Vec ι} (hv : S.ρ (-1) v = -v) (f : 𝓢(Pt, ℂ)) : S.φ v f S.Ω = 0 := by
  have h1 : ∀ w h, ⟪(S.φ w h S.Ω : H), S.φ w h S.Ω⟫_ℂ =
      ⟪(S.Ω : H), S.run [(S.star w, h.conj), (w, h)] S.Ω⟫_ℂ := fun w h => S.adj w h _ _
  have hst : S.ρ (-1) (S.star v) = -S.star v := by rw [← star_rho, hv, map_neg]
  have h2 : S.star (S.turn (S.star v)) = -S.turn v := by
    rw [star_turn, S.star_star, hv, turn, turn, map_neg, map_neg]
  have h3 : neg1 f.conj = (neg1 f).conj := rfl
  have h4 := S.run_refl [(S.star v, f.conj), (v, f)]
  have h5 : S.run ([(S.star v, f.conj), (v, f)].map fun p => (S.turn p.1, neg1 p.2)).reverse S.Ω =
      -S.run [(S.star (S.turn (S.star v)), (neg1 f.conj).conj), (S.turn (S.star v), neg1 f.conj)]
        S.Ω := by
    show S.φ (S.turn v) (neg1 f) (S.φ (S.turn (S.star v)) (neg1 f.conj) S.Ω) =
      -S.φ (S.star (S.turn (S.star v))) (neg1 f.conj).conj (S.φ (S.turn (S.star v)) (neg1 f.conj) S.Ω)
    rw [h2, h3, conj_conj', map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]
  rw [← h1, h5, Submodule.coe_neg, inner_neg_right, ← h1, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h4
  have h6 : ‖(S.φ v f S.Ω : H)‖ ^ 2 = -‖(S.φ (S.turn (S.star v)) (neg1 f.conj) S.Ω : H)‖ ^ 2 := by
    exact_mod_cast h4
  have h7 : ‖(S.φ v f S.Ω : H)‖ ^ 2 = 0 := by
    have := sq_nonneg ‖(S.φ v f S.Ω : H)‖
    have := sq_nonneg ‖(S.φ (S.turn (S.star v)) (neg1 f.conj) S.Ω : H)‖
    linarith
  exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h7))

theorem wd_last (n : ℕ) (v : Fin (n + 1) → Vec ι) (f : Fin (n + 1) → 𝓢(Pt, ℂ))
    (h : S.φ (v (Fin.last n)) (f (Fin.last n)) S.Ω = 0) : S.wd (n + 1) v f = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [wd_succ, ih _ _ h, map_zero]

theorem W_odd {k : ℕ} (v : Fin (k + 1) → Vec ι) (j : Fin (k + 1)) (hj : S.ρ (-1) (v j) = -v j) :
    S.W (k + 1) v = 0 := by
  have hE : ∀ u : Fin (k + 1) → Vec ι, S.ρ (-1) (u j) = -u j → ∀ x ∈ wedge 1 (k + 1),
      S.E 1 u x = 0 := fun u hu x hx => by
    obtain ⟨δ, hδ, h1, h2⟩ := exists_radius (Or.inl rfl) hx
    refine eq_of_product_tests (isOpen_wedge 1 (k + 1)) (S.E_continuousOn (Or.inl rfl) u)
      (h := fun _ => 0) continuousOn_const hx hδ fun f hf => ?_
    obtain ⟨h3, h4⟩ := product_support hδ hf
    rw [← S.W_wedge (Or.inl rfl) u _ h3 (h4.trans h1), W_prod,
      ← S.wd_perm (k + 1) (Equiv.swap j (Fin.last k)) u f fun a c hac x' y' hx' hy' =>
        h2 a c hac _ (hf a _ hx') _ (hf c _ hy'), S.wd_last]
    · simp
    · rw [Equiv.swap_apply_right]
      exact S.odd_vacuum hu _
  have hG : ∀ z ∈ orderedTube (k + 1), S.G k v z = 0 := fun z hz => by
    refine eqOn_of_wedge (B := fun _ => 0) (S.G_holo v) (differentiableOn_const _) (fun x hx => ?_) hz
    have h1 := hE (fun i => S.b (quarter (-1)) (v i)) (by rw [center_b, hj, map_neg]) x hx
    rw [E] at h1
    have h2 : (fun i => S.b (quarter 1) (S.b (quarter (-1)) (v i))) = v := funext fun i => by
      rw [b_add, show quarter 1 + quarter (-1) = 0 by simp [quarter], b_zero]
    rwa [h2] at h1
  refine ContinuousLinearMap.ext fun f => tendsto_nhds_unique (S.G_boundary v f) ?_
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  exact mul_eq_zero_of_left (hG _ (tube_ordered (ladder_tube x hε))) _

theorem eq_zero_of_words {x : H} (h : ∀ l, ⟪(S.run l S.Ω : H), x⟫_ℂ = 0) : x = 0 := by
  have h1 : ∀ y ∈ Submodule.span ℂ (Set.range fun l => (S.run l S.Ω : H)), ⟪y, x⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact h l
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have h2 : (fun y : H => ⟪y, x⟫_ℂ) = fun _ => 0 :=
    Continuous.ext_on S.cyclic (by fun_prop) continuous_const h1
  exact inner_self_eq_zero.mp (congrFun h2 x)

theorem odd_eq_zero {v : Vec ι} (hv : S.ρ (-1) v = -v) : v = 0 := by
  have key : ∀ u : Vec ι, S.ρ (-1) u = -u → ∀ f l, S.φ u f (S.run l S.Ω) = 0 := fun u hu f l => by
    refine Subtype.ext (S.eq_zero_of_words fun m => ?_)
    rw [inner_run, ← run_cons (p := (u, f)), ← run_append]
    set L := (m.map fun p => (S.star p.1, p.2.conj)).reverse with hL
    have h1 : ∀ (M : List (Vec ι × 𝓢(Pt, ℂ))) (n : ℕ), M.length = n + 1 → (u, f) ∈ M →
        ⟪(S.Ω : H), S.run M S.Ω⟫_ℂ = 0 := fun M n hn hM => by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hM
      have h2 := S.W_odd (k := n) (fun i => (M.get (Fin.cast hn.symm i)).1) (Fin.cast hn j) (by
        show S.ρ (-1) (M.get j).1 = -(M.get j).1
        rw [hj, hu])
      have h3 := S.W_prod (n + 1) (fun i => (M.get (Fin.cast hn.symm i)).1)
        fun i => (M.get (Fin.cast hn.symm i)).2
      rw [h2, wd] at h3
      have h4 : (List.ofFn fun i : Fin (n + 1) => ((M.get (Fin.cast hn.symm i)).1,
          (M.get (Fin.cast hn.symm i)).2)) = M :=
        List.ext_getElem (by rw [List.length_ofFn, hn]) fun i h5 h6 => by
          rw [List.getElem_ofFn]
          rfl
      rw [h4] at h3
      exact h3.symm
    exact h1 _ (L.length + l.length) (by simp [Nat.add_assoc]) (by simp)
  refine S.inj v (LinearMap.ext fun f => LinearMap.ext fun χ => ?_)
  refine Subtype.ext (S.eq_zero_of_words fun l => ?_)
  rw [S.adj', key (S.star v) (by rw [← star_rho, hv, map_neg])]
  exact inner_zero_left _

theorem rho_neg_one : S.ρ (-1) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : S.ρ (-1) (S.ρ (-1) v) = v := by
    have h : S.ρ (-1) * S.ρ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
    exact congrArg (fun B : Op ι => B v) h
  show S.ρ (-1) v = v
  exact sub_eq_zero.mp (S.odd_eq_zero (by rw [map_sub, h1, neg_sub]))

theorem turn_eq (v : Vec ι) : S.turn v = pctOp S.ρ S.b v := by
  have h1 : S.b (-(Real.pi * Complex.I)) = S.b (Real.pi * Complex.I) :=
    boost_neg_pi S.b_diff S.b_real S.rho_neg_one
  have h2 : S.ρ (zRotation Real.pi) * S.b (Real.pi * Complex.I) =
      S.b (Real.pi * Complex.I) * S.ρ (zRotation Real.pi) :=
    congrFun (eq_of_eq_on_real (f := fun s => S.ρ (zRotation Real.pi) * S.b s)
      (g := fun s => S.b s * S.ρ (zRotation Real.pi)) (S.b_diff.const_mul _) (S.b_diff.mul_const _)
        fun t => by rw [S.b_real, ← map_mul, ← map_mul, zRot_boost]) _
  rw [turn, h1, pctOp, ← h2]
  rfl

theorem turn_turn (v : Vec ι) : S.turn (S.turn v) = v := by
  rw [turn_eq, turn_eq]
  exact congrArg (fun B : Op ι => B v) (pctOp_sq S.b_diff S.b_real)

theorem turn_rho (A : SL2C) (v : Vec ι) : S.turn (S.ρ A v) = S.ρ A (S.turn v) := by
  rw [turn_eq, turn_eq]
  exact congrArg (fun B : Op ι => B v) (pctOp_comm S.b_diff S.b_real A)

theorem star_turn' (v : Vec ι) : S.star (S.turn v) = S.turn (S.star v) := by
  rw [star_turn, rho_neg_one]
  rfl

def rflPair (p : Vec ι × 𝓢(Pt, ℂ)) : Vec ι × 𝓢(Pt, ℂ) := (S.turn (S.star p.1), neg1 p.2.conj)

theorem rflPair_rflPair (p : Vec ι × 𝓢(Pt, ℂ)) : S.rflPair (S.rflPair p) = p := by
  refine Prod.ext ?_ (SchwartzMap.ext fun x => ?_)
  · show S.turn (S.star (S.turn (S.star p.1))) = p.1
    rw [star_turn', S.star_star, turn_turn]
  · show conj (conj (p.2 (- -x))) = p.2 x
    rw [Complex.conj_conj, neg_neg]

theorem gram (l m : List (Vec ι × 𝓢(Pt, ℂ))) :
    ⟪(S.run (l.map S.rflPair) S.Ω : H), S.run (m.map S.rflPair) S.Ω⟫_ℂ =
      ⟪(S.run m S.Ω : H), S.run l S.Ω⟫_ℂ := by
  rw [inner_run, inner_run, ← run_append, ← run_append, S.run_refl (_ ++ l)]
  congr 3
  rw [List.map_append, List.reverse_append, List.map_reverse, List.reverse_reverse, List.map_map,
    List.map_map]
  congr 2
  refine congrArg (List.map · l) (funext fun p => Prod.ext ?_ (SchwartzMap.ext fun x => ?_))
  · show S.star (S.turn (S.star p.1)) = S.turn p.1
    rw [star_turn', S.star_star]
  · exact Complex.conj_conj (p.2 (-x))

def comb : (List (Vec ι × 𝓢(Pt, ℂ)) →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ fun l => (S.run l S.Ω : H)

def reflWord (l : List (Vec ι × 𝓢(Pt, ℂ))) : H := S.run (l.map S.rflPair) S.Ω

def combRefl : (List (Vec ι × 𝓢(Pt, ℂ)) →₀ ℂ) →ₛₗ[starRingEnd ℂ] H where
  toFun x := x.sum fun l c => conj c • S.reflWord l
  map_add' x y := Finsupp.sum_add_index' (fun l => by rw [map_zero, zero_smul])
    fun l a b => by rw [map_add, add_smul]
  map_smul' c x := by
    rw [Finsupp.sum_smul_index' fun l => by rw [map_zero, zero_smul], Finsupp.sum, Finsupp.sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_mul, map_mul, mul_smul]

theorem dense_comb : DenseRange S.comb := by
  have h := S.cyclic
  rw [← Finsupp.range_linearCombination] at h
  exact h

theorem norm_combRefl (x : List (Vec ι × 𝓢(Pt, ℂ)) →₀ ℂ) : ‖S.combRefl x‖ = ‖S.comb x‖ := by
  have hg : ∀ l m, ⟪S.reflWord l, S.reflWord m⟫_ℂ = ⟪(S.run m S.Ω : H), S.run l S.Ω⟫_ℂ := S.gram
  have h : ⟪S.combRefl x, S.combRefl x⟫_ℂ = ⟪S.comb x, S.comb x⟫_ℂ := by
    show ⟪x.sum fun l c => conj c • S.reflWord l, x.sum fun l c => conj c • S.reflWord l⟫_ℂ =
      ⟪x.sum fun l c => c • (S.run l S.Ω : H), x.sum fun l c => c • (S.run l S.Ω : H)⟫_ℂ
    simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.conj_conj]
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖S.combRefl x‖ ^ 2 = ‖S.comb x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

def Θ : H →ₛₗᵢ[starRingEnd ℂ] H :=
  S.combRefl.extendOfIsometry (e := S.comb) S.dense_comb S.norm_combRefl

theorem Θ_run (l : List (Vec ι × 𝓢(Pt, ℂ))) :
    S.Θ (S.run l S.Ω) = S.run (l.map S.rflPair) S.Ω := by
  have h1 : S.comb (Finsupp.single l 1) = S.run l S.Ω := by
    rw [comb, Finsupp.linearCombination_single, one_smul]
  have h2 : S.combRefl (Finsupp.single l 1) = S.run (l.map S.rflPair) S.Ω := by
    show (Finsupp.single l 1).sum (fun l c => conj c • S.reflWord l) = S.reflWord l
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul]
  rw [← h1, ← h2]
  exact LinearMap.extendOfIsometry_eq _ S.dense_comb S.norm_combRefl _

theorem ext_words {A B : H → H} (hA : Continuous A) (hB : Continuous B) {σ : ℂ →+* ℂ}
    (hA1 : ∀ x y, A (x + y) = A x + A y) (hA2 : ∀ (c : ℂ) x, A (c • x) = σ c • A x)
    (hB1 : ∀ x y, B (x + y) = B x + B y) (hB2 : ∀ (c : ℂ) x, B (c • x) = σ c • B x)
    (h : ∀ l, A (S.run l S.Ω) = B (S.run l S.Ω)) (x : H) : A x = B x := by
  refine congrFun (Continuous.ext_on S.cyclic hA hB fun y hy => ?_) x
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    exact h l
  | zero =>
    have h1 := hA2 0 0
    have h2 := hB2 0 0
    rw [zero_smul, map_zero, zero_smul] at h1 h2
    rw [h1, h2]
  | add a b _ _ ha hb => rw [hA1, hB1, ha, hb]
  | smul c a _ ha => rw [hA2, hB2, ha]

theorem Θ_Θ (x : H) : S.Θ (S.Θ x) = x := by
  refine S.ext_words (A := fun x => S.Θ (S.Θ x)) (B := id) (σ := RingHom.id ℂ)
    (S.Θ.continuous.comp S.Θ.continuous) continuous_id (fun x y => by simp only [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, Complex.conj_conj, RingHom.id_apply])
    (fun x y => rfl) (fun c x => rfl) (fun l => ?_) x
  show S.Θ (S.Θ _) = _
  rw [Θ_run, Θ_run, List.map_map]
  have h : S.rflPair ∘ S.rflPair = id := funext S.rflPair_rflPair
  rw [h, List.map_id]
  rfl

theorem inner_Θ (x y : H) : ⟪S.Θ x, S.Θ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h1 : ∀ l y, ⟪(S.Θ (S.run l S.Ω)), S.Θ y⟫_ℂ = ⟪y, (S.run l S.Ω : H)⟫_ℂ := fun l y => by
    have h2 : ∀ y ∈ Submodule.span ℂ (Set.range fun l => (S.run l S.Ω : H)),
        ⟪(S.Θ (S.run l S.Ω)), S.Θ y⟫_ℂ = ⟪y, (S.run l S.Ω : H)⟫_ℂ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        simp only [Θ_run]
        exact S.gram l m
      | zero => rw [map_zero, inner_zero_left, inner_zero_right]
      | add a b _ _ ha hb => rw [map_add, inner_add_right, inner_add_left, ha, hb]
      | smul c a _ ha =>
        rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_left, ha]
    have hc := S.Θ.continuous
    exact congrFun (Continuous.ext_on S.cyclic (by fun_prop) (by fun_prop) h2) y
  have h2 : ∀ x ∈ Submodule.span ℂ (Set.range fun l => (S.run l S.Ω : H)),
      ⟪S.Θ x, S.Θ y⟫_ℂ = ⟪y, x⟫_ℂ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h1 l y
    | zero => rw [map_zero, inner_zero_left, inner_zero_right]
    | add a b _ _ ha hb => rw [map_add, inner_add_right, inner_add_left, ha, hb]
    | smul c a _ ha =>
      rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_left, ha, Complex.conj_conj]
  have hc := S.Θ.continuous
  exact congrFun (Continuous.ext_on S.cyclic (by fun_prop) (by fun_prop) h2) x

def negate (g : PoincareCover) : PoincareCover := ((-g.1 : MinkowskiSpace), g.2)

theorem neg1_act (g : PoincareCover) (f : 𝓢(Pt, ℂ)) :
    neg1 (actOne g f).conj = actOne (negate g) (neg1 f.conj) := SchwartzMap.ext fun x => by
  show conj (f (actPt g (-x))) = conj (f (-actPt (negate g) x))
  refine congrArg (fun y => conj (f y)) ?_
  show lorentzEquiv (sl2c_to_lorentz g.2) (-x - g.1) =
    -lorentzEquiv (sl2c_to_lorentz g.2) (x - -g.1)
  rw [← map_neg]
  congr 1
  abel

theorem Θ_U (g : PoincareCover) (x : H) : S.Θ (S.U g x) = S.U (negate g) (S.Θ x) := by
  refine S.ext_words (A := fun x => S.Θ (S.U g x)) (B := fun x => S.U (negate g) (S.Θ x))
    (σ := starRingEnd ℂ) (S.Θ.continuous.comp (S.U g).continuous)
    ((S.U _).continuous.comp S.Θ.continuous) (fun x y => by simp only [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, map_smul])
    (fun x y => by simp only [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, map_smul]) (fun l => ?_) x
  simp only [U_run, Θ_run, List.map_map]
  congr 3
  funext p
  refine Prod.ext ?_ (neg1_act g p.2)
  show S.turn (S.star (S.ρ g.2 p.1)) = S.ρ g.2 (S.turn (S.star p.1))
  rw [star_rho, turn_rho]

end Sys

end PhysProof.PCT
