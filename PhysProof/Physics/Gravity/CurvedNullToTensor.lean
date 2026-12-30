import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.NullConeConformalSignature
import PhysProof.Util.AssertPureKernel
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry

/-! Curved Null-to-Tensor Theorem — Null-cone proportionality and trace on Lorentzian metrics. -/

noncomputable section

namespace PhysProof.CurvedNullToTensor

open Set Filter Topology Matrix CoordinateCurvature
open scoped ContDiff

section AbstractLorentzian

def minkowskiDiag {d : ℕ} [NeZero d] (i j : Fin d) : ℝ :=
  if i = j then (if i = 0 then -1 else 1) else 0

theorem minkowskiDiag_symm {d : ℕ} [NeZero d] (i j : Fin d) :
    minkowskiDiag i j = minkowskiDiag j i := by
  unfold minkowskiDiag
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem minkowskiDiag_mul_self {d : ℕ} [NeZero d] (i : Fin d) :
    minkowskiDiag i i * minkowskiDiag i i = 1 := by
  unfold minkowskiDiag
  simp only [↓reduceIte]
  split_ifs <;> norm_num

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LorentzOrthonormalBasis (g : LinearMap.BilinForm ℝ V) (d : ℕ) [NeZero d] where
  basis : Module.Basis (Fin d) ℝ V
  orthonormal : ∀ i j : Fin d, g (basis i) (basis j) = minkowskiDiag i j

def HasLorentzianSignature (g : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ u v, g u v = g v u) ∧
    ∃ (d : ℕ) (_ : NeZero d), 2 ≤ d ∧ Nonempty (LorentzOrthonormalBasis g d)

theorem LorentzOrthonormalBasis.finrank_eq {g : LinearMap.BilinForm ℝ V} {d : ℕ} [NeZero d]
    (ob : LorentzOrthonormalBasis g d) : Module.finrank ℝ V = d := by
  rw [Module.finrank_eq_card_basis ob.basis, Fintype.card_fin]

theorem HasLorentzianSignature.finrank_ge_two {g : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) : 2 ≤ Module.finrank ℝ V := by
  obtain ⟨-, d, _, hd, ⟨ob⟩⟩ := hg
  rwa [ob.finrank_eq]

theorem HasLorentzianSignature.exists_nonzero_null {g : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) : ∃ k : V, k ≠ 0 ∧ g k k = 0 := by
  obtain ⟨-, d, _, hd, ⟨ob⟩⟩ := hg
  let i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [i1] at this
  refine ⟨ob.basis 0 + ob.basis i1, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun v => ob.basis.repr v 0) h0
    simp [hi1.symm] at hcoeff
  · simp only [map_add, LinearMap.add_apply, ob.orthonormal, minkowskiDiag, hi1, hi1.symm,
      ite_true, ite_false]
    norm_num

def IsNondegenerate (g : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ u : V, (∀ v : V, g u v = 0) → u = 0

theorem HasLorentzianSignature.nondegenerate {g : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) : IsNondegenerate g := by
  obtain ⟨-, d, _, _, ⟨ob⟩⟩ := hg
  intro u hu
  rw [← ob.basis.sum_repr u]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := hu (ob.basis j)
  rw [← ob.basis.sum_repr u, map_sum, LinearMap.sum_apply] at hj
  have hsum : ∑ i : Fin d, g (ob.basis.repr u i • ob.basis i) (ob.basis j) =
      ob.basis.repr u j * minkowskiDiag j j := by
    rw [Finset.sum_eq_single j]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ob.orthonormal]
    · intro i _ hij
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ob.orthonormal, minkowskiDiag,
        ite_eq_right hij, mul_zero]
    · simp
  rw [hsum] at hj
  have hdiag : minkowskiDiag j j ≠ 0 := by
    unfold minkowskiDiag
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  have hc : ob.basis.repr u j = 0 := (mul_eq_zero.1 hj).resolve_right hdiag
  rw [hc, zero_smul]

theorem HasLorentzianSignature.isLorentzForm {g : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) : NullCone.IsLorentzForm g := by
  obtain ⟨hsym, d, _, _, ⟨ob⟩⟩ := hg
  refine ⟨hsym, ob.basis 0, by rw [ob.orthonormal]; simp [minkowskiDiag], fun v hv hne => ?_⟩
  have hrepr0 : ob.basis.repr v 0 = 0 := by
    rw [← ob.basis.sum_repr v, map_sum] at hv
    have hsum : ∑ i : Fin d, g (ob.basis 0) (ob.basis.repr v i • ob.basis i) =
        -(ob.basis.repr v 0) := by
      rw [Finset.sum_eq_single 0]
      · rw [map_smul, smul_eq_mul, ob.orthonormal]
        simp [minkowskiDiag]
      · intro i _ hi
        rw [map_smul, smul_eq_mul, ob.orthonormal, minkowskiDiag,
          ite_eq_right hi.symm, mul_zero]
      · simp
    rw [hsum] at hv
    linarith
  have hval : g v v = ∑ i ∈ Finset.univ.erase (0 : Fin d), (ob.basis.repr v i) ^ 2 := by
    have hrep := ob.basis.sum_repr v
    calc g v v
        = g (∑ i : Fin d, ob.basis.repr v i • ob.basis i) v := by rw [hrep]
      _ = ∑ i : Fin d, g (ob.basis.repr v i • ob.basis i)
            (∑ j : Fin d, ob.basis.repr v j • ob.basis j) := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrep]
      _ = ∑ i : Fin d, (ob.basis.repr v i) ^ 2 * minkowskiDiag i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
          rw [Finset.sum_eq_single i]
          · rw [map_smul, smul_eq_mul, ob.orthonormal]
            ring
          · intro j _ hji
            rw [map_smul, smul_eq_mul, ob.orthonormal, minkowskiDiag,
              ite_eq_right hji.symm, mul_zero]
          · simp
      _ = ∑ i ∈ Finset.univ.erase (0 : Fin d), (ob.basis.repr v i) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hrepr0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
          exact Finset.sum_congr rfl fun i hi => by
            simp [minkowskiDiag, (Finset.mem_erase.1 hi).1]
  rw [hval]
  have hex : ∃ i ∈ Finset.univ.erase (0 : Fin d), ob.basis.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← ob.basis.sum_repr v]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; rw [hrepr0, zero_smul]
    · rw [hall i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), zero_smul]
  obtain ⟨i, hi, hne_i⟩ := hex
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, sq_pos_of_ne_zero hne_i⟩

theorem hasLorentzianSignature_iff_isLorentzForm [FiniteDimensional ℝ V]
    {g : LinearMap.BilinForm ℝ V} :
    HasLorentzianSignature g ↔ NullCone.IsLorentzForm g ∧ 2 ≤ Module.finrank ℝ V := by
  refine ⟨fun hg => ⟨hg.isLorentzForm, hg.finrank_ge_two⟩, ?_⟩
  rintro ⟨hL, hdim⟩
  obtain ⟨n, e, he⟩ := NullCone.isLorentzForm_iff_exists_equiv.1 hL
  have hcard : Module.finrank ℝ V = n + 1 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    omega
  have hd : 2 ≤ n + 1 := by omega
  let b : Module.Basis (Fin (n + 1)) ℝ V :=
    Module.Basis.ofEquivFun
      { toFun := fun v i =>
          if h : i = 0 then (e v).1
          else (e v).2 ⟨i.val - 1, by
            have hi0 : i.val ≠ 0 := fun hz => h (Fin.ext hz)
            omega⟩
        invFun := fun c => e.symm (c 0, WithLp.toLp 2 (fun j : Fin n => c j.succ))
        map_add' := fun u v => by
          ext i
          by_cases h : i = 0 <;> simp [h]
        map_smul' := fun r v => by
          ext i
          by_cases h : i = 0 <;> simp [h]
        left_inv := fun v => by
          apply e.injective
          simp only [LinearEquiv.apply_symm_apply]
          refine Prod.ext (by simp) ?_
          ext j
          have hs : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
          simp [hs]
        right_inv := fun c => by
          ext i
          simp only [LinearEquiv.apply_symm_apply]
          by_cases h : i = 0
          · subst h; simp
          · simp only [dite_eq_right h]
            congr 1
            ext
            have hi0 : i.val ≠ 0 := fun hz => h (Fin.ext hz)
            simp only [Fin.val_succ]
            omega }
  have hb_apply : ∀ (i : Fin (n + 1)),
      e (b i) = if h : i = 0 then (1, 0)
        else (0, WithLp.toLp 2 (Pi.single (⟨i.val - 1, by
          have hi0 : i.val ≠ 0 := fun hz => h (Fin.ext hz)
          omega⟩ : Fin n) (1 : ℝ))) := by
    intro i
    have hrepr : ∀ j : Fin (n + 1), b.repr (b i) j = if i = j then 1 else 0 := fun j => by
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    have h0 : (e (b i)).1 = if i = 0 then 1 else 0 := by
      have h := hrepr 0
      simpa [b] using h
    split_ifs with hi
    · subst hi
      refine Prod.ext (by simpa using h0) ?_
      ext k
      have hk := hrepr k.succ
      have hks : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
      have hk' : (e (b 0)).2 k = if (0 : Fin (n + 1)) = k.succ then 1 else 0 := by
        simpa [b, hks] using hk
      simpa [hks.symm] using hk'
    · refine Prod.ext (by simpa [hi] using h0) ?_
      ext k
      have hk := hrepr k.succ
      have hks : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
      have hk' : (e (b i)).2 k = if i = k.succ then 1 else 0 := by
        simpa [b, hks] using hk
      simp only [Pi.single_apply]
      rw [hk']
      have hi0 : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      have hiff : (⟨i.val - 1, by omega⟩ : Fin n) = k ↔ i = k.succ := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only at hv
          ext
          simp only [Fin.val_succ]
          omega
        · intro h
          subst h
          ext
          simp
      by_cases hki : i = k.succ
      · simp [hki]
      · have hnk : k ≠ ⟨i.val - 1, by omega⟩ := fun h => hki (hiff.1 h.symm)
        simp [hki, hnk]
  refine ⟨hL.1, n + 1, inferInstance, hd, ⟨⟨b, fun i j => ?_⟩⟩⟩
  rw [he, hb_apply i, hb_apply j, NullCone.minkowskiForm_apply]
  split_ifs with hi hj hj
  · subst hi; subst hj
    simp [minkowskiDiag]
  · subst hi
    simp [minkowskiDiag, Ne.symm hj]
  · subst hj
    simp [minkowskiDiag, hi]
  · have hi0 : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
    have hj0 : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
    simp only [mul_zero, sub_zero, minkowskiDiag]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
    · simp only [↓reduceIte, one_mul]
      have hiff : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only at hv
          ext; omega
        · intro h; subst h; rfl
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hiff, hij]
    · intro k _ hk; simp [hk]
    · simp

section IntrinsicTrace

variable [FiniteDimensional ℝ V]

def metricDualEquiv (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g) :
    V ≃ₗ[ℝ] Module.Dual ℝ V :=
  let f : V →ₗ[ℝ] Module.Dual ℝ V := g
  have hinj : Function.Injective f := fun u v huv => by
    have hsub : g (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact sub_eq_zero.1 (hg (u - v) fun w => by rw [hsub]; rfl)
  have hfin : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

def raiseOp (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V :=
  (metricDualEquiv g hg).symm.toLinearMap.comp B

theorem raiseOp_spec (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B : LinearMap.BilinForm ℝ V) (u v : V) :
    g (raiseOp g hg B u) v = B u v := by
  change (metricDualEquiv g hg) ((metricDualEquiv g hg).symm (B u)) v = B u v
  rw [LinearEquiv.apply_symm_apply]

theorem raiseOp_self (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g) :
    raiseOp g hg g = LinearMap.id := by
  ext u
  exact (metricDualEquiv g hg).symm_apply_apply u

theorem raiseOp_add (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B₁ B₂ : LinearMap.BilinForm ℝ V) :
    raiseOp g hg (B₁ + B₂) = raiseOp g hg B₁ + raiseOp g hg B₂ := by
  ext u
  simp [raiseOp]

theorem raiseOp_sub (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B₁ B₂ : LinearMap.BilinForm ℝ V) :
    raiseOp g hg (B₁ - B₂) = raiseOp g hg B₁ - raiseOp g hg B₂ := by
  ext u
  simp [raiseOp]

theorem raiseOp_smul (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g) (c : ℝ)
    (B : LinearMap.BilinForm ℝ V) :
    raiseOp g hg (c • B) = c • raiseOp g hg B := by
  ext u
  simp [raiseOp]

def metricTrace (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B : LinearMap.BilinForm ℝ V) : ℝ :=
  LinearMap.trace ℝ V (raiseOp g hg B)

theorem metricTrace_self (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g) :
    metricTrace g hg g = (Module.finrank ℝ V : ℝ) := by
  unfold metricTrace
  rw [raiseOp_self, LinearMap.trace_id]

theorem metricTrace_add (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B₁ B₂ : LinearMap.BilinForm ℝ V) :
    metricTrace g hg (B₁ + B₂) = metricTrace g hg B₁ + metricTrace g hg B₂ := by
  unfold metricTrace
  rw [raiseOp_add, map_add]

theorem metricTrace_sub (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g)
    (B₁ B₂ : LinearMap.BilinForm ℝ V) :
    metricTrace g hg (B₁ - B₂) = metricTrace g hg B₁ - metricTrace g hg B₂ := by
  unfold metricTrace
  rw [raiseOp_sub, map_sub]

theorem metricTrace_smul (g : LinearMap.BilinForm ℝ V) (hg : IsNondegenerate g) (c : ℝ)
    (B : LinearMap.BilinForm ℝ V) :
    metricTrace g hg (c • B) = c * metricTrace g hg B := by
  unfold metricTrace
  rw [raiseOp_smul, map_smul, smul_eq_mul]

theorem metricTrace_eq_orthonormal_sum {g : LinearMap.BilinForm ℝ V} (hg : IsNondegenerate g)
    {d : ℕ} [NeZero d] (ob : LorentzOrthonormalBasis g d) (B : LinearMap.BilinForm ℝ V) :
    metricTrace g hg B =
      -(B (ob.basis 0) (ob.basis 0)) +
        ∑ i ∈ Finset.univ.erase (0 : Fin d), B (ob.basis i) (ob.basis i) := by
  unfold metricTrace
  rw [LinearMap.trace_eq_matrix_trace ℝ ob.basis, Matrix.trace]
  have hdiag : ∀ i : Fin d,
      LinearMap.toMatrix ob.basis ob.basis (raiseOp g hg B) i i =
        minkowskiDiag i i * B (ob.basis i) (ob.basis i) := by
    intro i
    have hspec := raiseOp_spec g hg B (ob.basis i) (ob.basis i)
    have hexp := ob.basis.sum_repr (raiseOp g hg B (ob.basis i))
    rw [← hexp, map_sum, LinearMap.sum_apply] at hspec
    have hsum : ∑ j : Fin d,
        g (ob.basis.repr (raiseOp g hg B (ob.basis i)) j • ob.basis j) (ob.basis i) =
        ob.basis.repr (raiseOp g hg B (ob.basis i)) i * minkowskiDiag i i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ob.orthonormal]
      · intro j _ hji
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ob.orthonormal, minkowskiDiag,
          ite_eq_right hji, mul_zero]
      · simp
    rw [hsum] at hspec
    rw [LinearMap.toMatrix_apply]
    have hmul := congrArg (fun t => minkowskiDiag i i * t) hspec
    rw [← mul_assoc, mul_comm (minkowskiDiag i i), mul_assoc, minkowskiDiag_mul_self, mul_one]
      at hmul
    exact hmul
  change ∑ i : Fin d, LinearMap.toMatrix ob.basis ob.basis (raiseOp g hg B) i i = _
  simp only [hdiag]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
  congr 1
  · simp [minkowskiDiag]
  · exact Finset.sum_congr rfl fun i hi => by
      simp [minkowskiDiag, (Finset.mem_erase.1 hi).1]

end IntrinsicTrace

section NullToTensorGeneral

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem null_vanishing_proportional {g B : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hB : ∀ u v, B u v = B v u)
    (hnull : ∀ k : V, g k k = 0 → B k k = 0) :
    ∃ f : ℝ, ∀ u v : V, B u v = f * g u v := by
  obtain ⟨-, d, _, _, ⟨ob⟩⟩ := hg
  set f := -(B (ob.basis 0) (ob.basis 0)) with hf
  have h0i : ∀ i : Fin d, i ≠ 0 →
      B (ob.basis 0) (ob.basis i) = 0 ∧ B (ob.basis i) (ob.basis i) = f := by
    intro i hi
    have hgp : g (ob.basis 0 + ob.basis i) (ob.basis 0 + ob.basis i) = 0 := by
      simp only [map_add, LinearMap.add_apply, ob.orthonormal, minkowskiDiag, hi, hi.symm,
        ite_true, ite_false]
      norm_num
    have hgm : g (ob.basis 0 - ob.basis i) (ob.basis 0 - ob.basis i) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, ob.orthonormal, minkowskiDiag, hi, hi.symm,
        ite_true, ite_false]
      norm_num
    have hp := hnull (ob.basis 0 + ob.basis i) hgp
    have hm := hnull (ob.basis 0 - ob.basis i) hgm
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      hB (ob.basis i) (ob.basis 0)] at hp hm
    exact ⟨by linarith, by linarith⟩
  have hij : ∀ i j : Fin d, i ≠ 0 → j ≠ 0 → i ≠ j → B (ob.basis i) (ob.basis j) = 0 := by
    intro i j hi hj hne
    let k : V := (5 : ℝ) • ob.basis 0 + (3 : ℝ) • ob.basis i + (4 : ℝ) • ob.basis j
    have hgk : g k k = 0 := by
      simp only [k, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ob.orthonormal, minkowskiDiag, hi, hj, hi.symm, hj.symm, hne, hne.symm, ite_true,
        ite_false]
      ring
    have hBk := hnull k hgk
    simp only [k, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB (ob.basis i) (ob.basis 0), hB (ob.basis j) (ob.basis 0), hB (ob.basis j) (ob.basis i),
      (h0i i hi).1, (h0i j hj).1, (h0i i hi).2, (h0i j hj).2] at hBk
    have hB00 : B (ob.basis 0) (ob.basis 0) = -f := by linarith
    rw [hB00] at hBk
    linarith
  have hbasis : ∀ i j : Fin d, B (ob.basis i) (ob.basis j) = f * g (ob.basis i) (ob.basis j) := by
    intro i j
    rw [ob.orthonormal]
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp [minkowskiDiag, hf]
      · simp [minkowskiDiag, Ne.symm hj, (h0i j hj).1]
    · by_cases hj : j = 0
      · subst hj; rw [hB, (h0i i hi).1]; simp [minkowskiDiag, hi]
      · by_cases hne : i = j
        · subst hne; simp [minkowskiDiag, hi, (h0i i hi).2]
        · simp [minkowskiDiag, hne, hij i j hi hj hne]
  refine ⟨f, fun u v => ?_⟩
  conv_lhs => rw [← ob.basis.sum_repr u, ← ob.basis.sum_repr v]
  conv_rhs => rw [← ob.basis.sum_repr u, ← ob.basis.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hbasis j i]
  ring

omit [FiniteDimensional ℝ V] in
theorem null_to_tensor_general {g S T : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hS : ∀ u v, S u v = S v u)
    (hT : ∀ u v, T u v = T v u) (c : ℝ) :
    (∀ k : V, g k k = 0 → S k k = c * T k k) ↔
      ∃ f : ℝ, ∀ u v : V, S u v = c * T u v + f * g u v := by
  constructor
  · intro hnull
    have hD : ∀ u v : V, (S - c • T) u v = (S - c • T) v u := fun u v => by
      simp [hS u v, hT u v]
    obtain ⟨f, hf⟩ := null_vanishing_proportional hg hD fun k hk => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith [hnull k hk]
    refine ⟨f, fun u v => ?_⟩
    have h := hf u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  · rintro ⟨f, hf⟩ k hk
    rw [hf k k, hk, mul_zero, add_zero]

theorem null_to_tensor_trace_eq {g S T : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) {c f : ℝ}
    (hf : ∀ u v : V, S u v = c * T u v + f * g u v) :
    (Module.finrank ℝ V : ℝ) ≠ 0 ∧
      f = (metricTrace g hg.nondegenerate S - c * metricTrace g hg.nondegenerate T) /
        (Module.finrank ℝ V : ℝ) := by
  have heq : S = c • T + f • g := by
    ext u v
    simp [hf u v]
  have htr : metricTrace g hg.nondegenerate S =
      c * metricTrace g hg.nondegenerate T + f * (Module.finrank ℝ V : ℝ) := by
    rw [heq, metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self]
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ V : ℝ) := by
    have h2 := hg.finrank_ge_two
    exact_mod_cast (by omega : 0 < Module.finrank ℝ V)
  have hdim_ne : (Module.finrank ℝ V : ℝ) ≠ 0 := hdim_pos.ne'
  refine ⟨hdim_ne, ?_⟩
  field_simp
  linarith

theorem null_to_tensor_unique_trace {g S T : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hS : ∀ u v, S u v = S v u)
    (hT : ∀ u v, T u v = T v u) (c : ℝ)
    (hnull : ∀ k : V, g k k = 0 → S k k = c * T k k) :
    (∃! f : ℝ, ∀ u v : V, S u v = c * T u v + f * g u v) ∧
      (Module.finrank ℝ V : ℝ) ≠ 0 ∧
      ∀ u v : V, S u v = c * T u v +
        ((metricTrace g hg.nondegenerate S - c * metricTrace g hg.nondegenerate T) /
          (Module.finrank ℝ V : ℝ)) * g u v := by
  obtain ⟨f, hf⟩ := (null_to_tensor_general hg hS hT c).1 hnull
  obtain ⟨hdim_ne, huniq⟩ := null_to_tensor_trace_eq hg hf
  refine ⟨⟨f, hf, fun f' hf' => ?_⟩, hdim_ne, fun u v => by rw [← huniq]; exact hf u v⟩
  rw [(null_to_tensor_trace_eq hg hf').2, ← huniq]

theorem trace_reversal_of_einstein_form {g S T : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hd3 : 3 ≤ Module.finrank ℝ V) {c Λ : ℝ}
    (hE : ∀ u v : V,
      S u v - (metricTrace g hg.nondegenerate S / 2) * g u v + Λ * g u v = c * T u v) :
    ((Module.finrank ℝ V : ℝ) - 2) ≠ 0 ∧
    metricTrace g hg.nondegenerate S =
      (2 / ((Module.finrank ℝ V : ℝ) - 2)) *
        ((Module.finrank ℝ V : ℝ) * Λ - c * metricTrace g hg.nondegenerate T) ∧
    ∀ u v : V, S u v =
      c * (T u v - (metricTrace g hg.nondegenerate T / ((Module.finrank ℝ V : ℝ) - 2)) * g u v) +
        (2 * Λ / ((Module.finrank ℝ V : ℝ) - 2)) * g u v := by
  set R := metricTrace g hg.nondegenerate S
  set trT := metricTrace g hg.nondegenerate T
  set dR : ℝ := (Module.finrank ℝ V : ℝ)
  have hd2_ne : dR - 2 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hd3
    linarith
  have hform : S = c • T + (R / 2 - Λ) • g := by
    ext u v
    have h := hE u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have htr : R = c * trT + (R / 2 - Λ) * dR := by
    have h := congrArg (metricTrace g hg.nondegenerate) hform
    rw [metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self] at h
    exact h
  have hR : R = (2 / (dR - 2)) * (dR * Λ - c * trT) := by
    field_simp
    linarith
  refine ⟨hd2_ne, hR, fun u v => ?_⟩
  have h := hE u v
  have hcoeff : R / 2 - Λ = -(c * trT / (dR - 2)) + 2 * Λ / (dR - 2) := by
    rw [hR]
    field_simp
    ring
  have h1 : S u v = c * T u v + (R / 2 - Λ) * g u v := by linarith
  rw [h1, hcoeff]
  ring

theorem dim_two_einstein_tensor_traceless {g S T : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hd2 : Module.finrank ℝ V = 2) {c Λ : ℝ}
    (hE : ∀ u v : V,
      S u v - (metricTrace g hg.nondegenerate S / 2) * g u v + Λ * g u v = c * T u v) :
    metricTrace g hg.nondegenerate (S - (metricTrace g hg.nondegenerate S / 2) • g) = 0 ∧
      2 * Λ = c * metricTrace g hg.nondegenerate T := by
  have hG :
      metricTrace g hg.nondegenerate (S - (metricTrace g hg.nondegenerate S / 2) • g) = 0 := by
    rw [metricTrace_sub, metricTrace_smul, metricTrace_self, hd2]
    norm_num
  have hform : (S - (metricTrace g hg.nondegenerate S / 2) • g) + Λ • g = c • T := by
    ext u v
    simpa [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hE u v
  have htr := congrArg (metricTrace g hg.nondegenerate) hform
  rw [metricTrace_add, hG, zero_add, metricTrace_smul, metricTrace_smul, metricTrace_self, hd2]
    at htr
  refine ⟨hG, ?_⟩
  norm_num at htr
  linarith

theorem dim_ge_three_lorentzian_scale_pos {g S : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) (hS : HasLorentzianSignature S)
    (hd3 : 3 ≤ Module.finrank ℝ V) (hnull : ∀ k : V, g k k = 0 → S k k = 0) :
    ∃ f : ℝ, 0 < f ∧ ∀ u v : V, S u v = f * g u v := by
  obtain ⟨f, hfpos, hf⟩ := (NullCone.exists_pos_scale_of_null hd3 hg.isLorentzForm
    hS.isLorentzForm).1 hnull
  exact ⟨f, hfpos, fun u v => by rw [hf]; simp⟩

end NullToTensorGeneral

end AbstractLorentzian

section MatrixAndCurved

def matrixBilin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : LinearMap.BilinForm ℝ (Fin d → ℝ) :=
  Matrix.toBilin' M

theorem matrixBilin_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    matrixBilin M u v = u ⬝ᵥ (M *ᵥ v) := by
  simp [matrixBilin, Matrix.toBilin'_apply']

theorem matrixBilin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M)
    (u v : Fin d → ℝ) : matrixBilin M u v = matrixBilin M v u := by
  rw [matrixBilin_apply, matrixBilin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hM, dotProduct_comm]

theorem single_dot_mulVec_single {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    (Pi.single a (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (M *ᵥ (Pi.single b (1 : ℝ) : Fin d → ℝ)) = M a b := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [Pi.single_eq_of_ne hjb]
    · simp
  · intro i _ hia
    simp [Pi.single_eq_of_ne hia]
  · simp

theorem metricTrace_matrixBilin {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.det ≠ 0) (hnd : IsNondegenerate (matrixBilin G)) (B : Matrix (Fin d) (Fin d) ℝ) :
    metricTrace (matrixBilin G) hnd (matrixBilin B) = ∑ i : Fin d, (G⁻¹ * B) i i := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hmulG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hunit
  have hraise : raiseOp (matrixBilin G) hnd (matrixBilin B) =
      Matrix.mulVecLin (B * G⁻¹)ᵀ := by
    refine LinearMap.ext fun u => ?_
    have hspec : ∀ w, matrixBilin G (raiseOp (matrixBilin G) hnd (matrixBilin B) u) w =
        matrixBilin G ((B * G⁻¹)ᵀ *ᵥ u) w := by
      intro w
      rw [raiseOp_spec, matrixBilin_apply, matrixBilin_apply]
      symm
      rw [Matrix.mulVec_transpose (B * G⁻¹) u, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.mul_assoc, hmulG, Matrix.mul_one,
        Matrix.dotProduct_mulVec]
    have hsub := hnd (raiseOp (matrixBilin G) hnd (matrixBilin B) u - (B * G⁻¹)ᵀ *ᵥ u) fun w => by
      rw [map_sub, LinearMap.sub_apply, hspec w, sub_self]
    exact sub_eq_zero.1 hsub
  unfold metricTrace
  rw [hraise, LinearMap.trace_eq_matrix_trace ℝ std]
  have hmat : LinearMap.toMatrix std std (Matrix.mulVecLin (B * G⁻¹)ᵀ) = (B * G⁻¹)ᵀ := by
    ext i j
    simp [std, Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  rw [hmat, Matrix.trace_transpose, Matrix.trace_mul_comm]
  rfl

theorem dim_two_null_cone_sign_ambiguity :
    let g : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := matrixBilin (Matrix.of minkowskiDiag)
    HasLorentzianSignature g ∧ HasLorentzianSignature (-g) ∧
      (∀ k : Fin 2 → ℝ, g k k = 0 → (-g) k k = 0) ∧
      (∀ u v : Fin 2 → ℝ, (-g) u v = (-1 : ℝ) * g u v) := by
  intro g
  have hgsym : ∀ u v, g u v = g v u := matrixBilin_symm (by
    ext i j; exact minkowskiDiag_symm j i)
  have hob_g : LorentzOrthonormalBasis g 2 :=
    { basis := Pi.basisFun ℝ (Fin 2)
      orthonormal := fun i j => by
        rw [matrixBilin_apply]
        simp [Pi.basisFun_apply, minkowskiDiag] }
  let swapB : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).reindex (Equiv.swap (0 : Fin 2) 1)
  have hob_ng : LorentzOrthonormalBasis (-g) 2 :=
    { basis := swapB
      orthonormal := fun i j => by
        simp only [swapB, Module.Basis.reindex_apply, Equiv.symm_swap, LinearMap.neg_apply,
          g, matrixBilin_apply, Pi.basisFun_apply, single_dot_mulVec_single]
        fin_cases i <;> fin_cases j <;> simp [minkowskiDiag] }
  refine ⟨⟨hgsym, 2, inferInstance, le_rfl, ⟨hob_g⟩⟩,
    ⟨fun u v => by simp [hgsym u v], 2, inferInstance, le_rfl, ⟨hob_ng⟩⟩,
    fun k hk => by simp [hk], fun u v => by simp⟩

theorem euclidean_null_to_tensor_fails :
    let g : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := matrixBilin (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let S : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := matrixBilin (Matrix.diagonal ![1, 0])
    let T : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := 0
    (∀ u v, g u v = g v u) ∧ (∀ u v, S u v = S v u) ∧ (∀ u v, T u v = T v u) ∧
      (∀ k : Fin 2 → ℝ, g k k = 0 → S k k = T k k) ∧
      ¬ ∃ f : ℝ, ∀ u v : Fin 2 → ℝ, S u v = T u v + f * g u v := by
  intro g S T
  refine ⟨matrixBilin_symm Matrix.transpose_one,
    matrixBilin_symm (Matrix.diagonal_transpose _), fun _ _ => rfl, ?_, ?_⟩
  · intro k hk
    rw [matrixBilin_apply] at hk
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two] at hk
    have hk0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    have hk1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    have hkz : k = 0 := by
      ext i; fin_cases i <;> assumption
    simp [hkz]
  · rintro ⟨f, hf⟩
    have h0 := hf ![1, 0] ![1, 0]
    have h1 := hf ![0, 1] ![0, 1]
    simp only [S, T, g, matrixBilin_apply, LinearMap.zero_apply, zero_add, Matrix.mulVec_diagonal,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith

def IsLorentzianMetricAt {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : Prop :=
  HasLorentzianSignature (matrixBilin (g x))

theorem curved_pointwise_einstein_form {d : ℕ} [NeZero d]
    {g T : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianMetricAt g x)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g x *ᵥ k) = 0 → k ⬝ᵥ (ricciMatrix g x *ᵥ k) = c * (k ⬝ᵥ (T x *ᵥ k))) :
    ∀ x ∈ U,
      (∃! f : ℝ, ricciMatrix g x = c • T x + f • g x) ∧
      ricciMatrix g x = c • T x +
        ((scalarCurvature g x - c * ∑ a : Fin d, raise g T x a a) / (d : ℝ)) • g x := by
  intro x hx
  have hRsymm : (ricciMatrix g x)ᵀ = ricciMatrix g x := by
    ext a b
    exact hg.ricci_symm hx b a
  have hS : ∀ u v, matrixBilin (ricciMatrix g x) u v = matrixBilin (ricciMatrix g x) v u :=
    matrixBilin_symm hRsymm
  have hT : ∀ u v, matrixBilin (T x) u v = matrixBilin (T x) v u :=
    matrixBilin_symm (hTsymm x hx)
  have hnull' : ∀ k : Fin d → ℝ,
      matrixBilin (g x) k k = 0 →
        matrixBilin (ricciMatrix g x) k k = c * matrixBilin (T x) k k := fun k hk => by
    rw [matrixBilin_apply] at hk ⊢
    rw [matrixBilin_apply]
    exact hnull x hx k hk
  obtain ⟨⟨f, hf_eq, hf_uniq⟩, -, hf_form⟩ :=
    null_to_tensor_unique_trace (hsig x hx) hS hT c hnull'
  have hmat_iff : ∀ s : ℝ,
      (ricciMatrix g x = c • T x + s • g x) ↔
      (∀ u v : Fin d → ℝ, matrixBilin (ricciMatrix g x) u v =
        c * matrixBilin (T x) u v + s * matrixBilin (g x) u v) := by
    intro s
    constructor
    · intro h u v
      rw [h, matrixBilin_apply, matrixBilin_apply, matrixBilin_apply]
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    · intro h
      ext a b
      have hab := h (Pi.single a 1) (Pi.single b 1)
      simp only [matrixBilin_apply, single_dot_mulVec_single, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] at hab ⊢
      exact hab
  have htrR : metricTrace (matrixBilin (g x)) (hsig x hx).nondegenerate
      (matrixBilin (ricciMatrix g x)) = scalarCurvature g x := by
    rw [metricTrace_matrixBilin (hg.det_ne_zero x hx), scalarCurvature_eq hg hx]
    rfl
  have htrT : metricTrace (matrixBilin (g x)) (hsig x hx).nondegenerate
      (matrixBilin (T x)) = ∑ a : Fin d, raise g T x a a := by
    rw [metricTrace_matrixBilin (hg.det_ne_zero x hx)]
    rfl
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  refine ⟨⟨f, (hmat_iff f).2 hf_eq, fun f' hf' => hf_uniq f' ((hmat_iff f').1 hf')⟩, ?_⟩
  rw [hmat_iff]
  simpa only [htrR, htrT, hfin] using hf_form

theorem divergence_congr_dim {d : ℕ} {g A B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (h : ∀ y ∈ U, A y = B y)
    {x : Fin d → ℝ} (hx : x ∈ U) (e : Fin d) :
    divergence g A e x = divergence g B e x := by
  have hr : ∀ y ∈ U, raise g A y = raise g B y := fun y hy => by rw [raise, raise, h y hy]
  unfold divergence
  rw [hr x hx, Finset.sum_congr rfl fun a _ => pd_congr hU (fun y hy => by rw [hr y hy]) hx a]

theorem divergence_smul_add_dim {d : ℕ} {g A B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (Fin d → ℝ)} (hg : IsMetricOn g U) (hA : Smooth U A) (hB : Smooth U B) (c : ℝ)
    {x : Fin d → ℝ} (hx : x ∈ U) (e : Fin d) :
    divergence g (fun y => c • A y + B y) e x =
      c * divergence g A e x + divergence g B e x := by
  have hrA : Smooth U (raise g A) := hg.smooth_inv.mul hA
  have hrB : Smooth U (raise g B) := hg.smooth_inv.mul hB
  have hraise : ∀ y, raise g (fun z => c • A z + B z) y = c • raise g A y + raise g B y :=
    fun y => by simp only [raise, Matrix.mul_add, Matrix.mul_smul]
  have hd : ∀ a, pd a (fun y => raise g (fun z => c • A z + B z) y a e) x =
      c * pd a (fun y => raise g A y a e) x + pd a (fun y => raise g B y a e) x := by
    intro a
    have hdA := hrA.apply_differentiableAt hg.isOpen hx a e
    have hdB := hrB.apply_differentiableAt hg.isOpen hx a e
    rw [← pd_const_mul c hdA, ← pd_add (hdA.const_mul c) hdB]
    exact pd_congr hg.isOpen (fun y _ => by rw [hraise y]; rfl) hx a
  unfold divergence
  rw [Finset.sum_congr rfl fun a _ => hd a]
  simp only [hraise, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
  simp only [mul_left_comm c]
  ring

theorem curved_einstein_equation_of_null_and_conservation {d : ℕ} [NeZero d]
    {g T : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianMetricAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g x *ᵥ k) = 0 → k ⬝ᵥ (ricciMatrix g x *ᵥ k) = c * (k ⬝ᵥ (T x *ᵥ k))) :
    ∃ Λ : ℝ, ∀ x ∈ U,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x = c • T x := by
  set f : (Fin d → ℝ) → ℝ := fun x =>
    (scalarCurvature g x - c * ∑ a : Fin d, raise g T x a a) / (d : ℝ) with hf
  have hric : ∀ x ∈ U, ricciMatrix g x = c • T x + f x • g x := fun x hx =>
    (curved_pointwise_einstein_form hg hsig hTsymm c hnull x hx).2
  have hfs : ContDiffOn ℝ ∞ f U := by
    have htr : ContDiffOn ℝ ∞ (fun x => ∑ a : Fin d, raise g T x a a) U :=
      ContDiffOn.sum fun a _ => (hg.smooth_inv.mul hT) a a
    exact (hg.smooth_scalarCurvature.sub (contDiffOn_const.mul htr)).div_const (d : ℝ)
  have hfg : Smooth U fun y => f y • g y := fun a b => hfs.mul (hg.smooth a b)
  have hgrad : ∀ x ∈ U, ∀ e, pd e (fun y => f y - 1 / 2 * scalarCurvature g y) x = 0 := by
    intro x hx e
    have h1 := contracted_bianchi hg hx e
    rw [divergence_congr_dim hg.isOpen hric hx e, divergence_smul_add_dim hg hT hfg c hx e,
      hcons x hx e, divergence_smul_metric hg hx (f := f) e] at h1
    have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature hx
    rw [pd_sub (differentiableAt_of_smoothOn hg.isOpen hfs hx) (hdR.const_mul _),
      pd_const_mul _ hdR]
    linarith
  have hds : ContDiffOn ℝ ∞ (fun y => f y - 1 / 2 * scalarCurvature g y) U :=
    hfs.sub (contDiffOn_const.mul hg.smooth_scalarCurvature)
  obtain ⟨a, ha⟩ := hg.isOpen.exists_is_const_of_fderiv_eq_zero hconn
    (hds.differentiableOn (by simp)) (fun x hx => by
      ext v
      have hv : v = ∑ e : Fin d, v e • (Pi.single e 1 : Fin d → ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hz : fderiv ℝ (fun y => f y - 1 / 2 * scalarCurvature g y) x v = 0 := by
        conv_lhs => rw [hv, map_sum]
        exact Finset.sum_eq_zero fun e _ => by
          rw [map_smul]
          exact (congrArg (v e • ·) (hgrad x hx e)).trans (smul_zero _)
      exact hz)
  refine ⟨-a, fun x hx => ?_⟩
  have hfa : f x = a + scalarCurvature g x / 2 := by
    have hax := ha x hx
    linarith
  rw [hric x hx, hfa, add_smul, neg_smul]
  abel

theorem curved_trace_reversed_einstein {d : ℕ} [NeZero d] (hd3 : 3 ≤ d)
    {g T : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianMetricAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g x *ᵥ k) = 0 → k ⬝ᵥ (ricciMatrix g x *ᵥ k) = c * (k ⬝ᵥ (T x *ᵥ k))) :
    ((d : ℝ) - 2) ≠ 0 ∧
    ∃ Λ : ℝ, ∀ x ∈ U,
      scalarCurvature g x =
        (2 / ((d : ℝ) - 2)) * ((d : ℝ) * Λ - c * ∑ a : Fin d, raise g T x a a) ∧
      ricciMatrix g x =
        c • (T x - ((∑ a : Fin d, raise g T x a a) / ((d : ℝ) - 2)) • g x) +
          (2 * Λ / ((d : ℝ) - 2)) • g x := by
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  obtain ⟨Λ, hΛ⟩ :=
    curved_einstein_equation_of_null_and_conservation hg hconn hsig hT hTsymm hcons c hnull
  refine ⟨hd2_ne, Λ, fun x hx => ?_⟩
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hsigx : HasLorentzianSignature (matrixBilin (g x)) := hsig x hx
  have htrR : metricTrace (matrixBilin (g x)) hsigx.nondegenerate
      (matrixBilin (ricciMatrix g x)) = scalarCurvature g x := by
    rw [metricTrace_matrixBilin (hg.det_ne_zero x hx), scalarCurvature_eq hg hx]
    rfl
  have htrT : metricTrace (matrixBilin (g x)) hsigx.nondegenerate
      (matrixBilin (T x)) = ∑ a : Fin d, raise g T x a a := by
    rw [metricTrace_matrixBilin (hg.det_ne_zero x hx)]
    rfl
  have hE : ∀ u v : Fin d → ℝ,
      matrixBilin (ricciMatrix g x) u v -
          (metricTrace (matrixBilin (g x)) hsigx.nondegenerate
            (matrixBilin (ricciMatrix g x)) / 2) * matrixBilin (g x) u v +
          Λ * matrixBilin (g x) u v =
        c * matrixBilin (T x) u v := by
    intro u v
    rw [htrR]
    have h := congrArg (fun M => u ⬝ᵥ (M *ᵥ v)) (hΛ x hx)
    simp only [matrixBilin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h ⊢
    exact h
  obtain ⟨-, hR, hRev⟩ := trace_reversal_of_einstein_form hsigx (by omega) hE
  rw [htrR, htrT, hfin] at hR
  rw [htrT, hfin] at hRev
  refine ⟨hR, ?_⟩
  ext a b
  have hab := hRev (Pi.single a 1) (Pi.single b 1)
  simp only [matrixBilin_apply, single_dot_mulVec_single,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
  exact hab

end MatrixAndCurved

section CurvedMetricWitness

variable {d : ℕ} [NeZero d]

def minkowskiMat : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of minkowskiDiag

theorem minkowskiMat_mul_self : minkowskiMat (d := d) * minkowskiMat = 1 := by
  ext a b
  simp only [Matrix.mul_apply, minkowskiMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst h
      simp [minkowskiDiag_mul_self]
    · simp [minkowskiDiag, h]
  · intro c _ hca
    simp [minkowskiDiag, Ne.symm hca]
  · simp

def expFLRW (α : ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (2 * α * x 0) • minkowskiMat

def expFLRWInv (α : ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(2 * α * x 0)) • minkowskiMat

theorem expFLRW_mul_inv (α : ℝ) (x : Fin d → ℝ) :
    expFLRW α x * expFLRWInv α x = 1 := by
  unfold expFLRW expFLRWInv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul, minkowskiMat_mul_self]

theorem expFLRW_inv (α : ℝ) (x : Fin d → ℝ) : (expFLRW α x)⁻¹ = expFLRWInv α x :=
  Matrix.inv_eq_right_inv (expFLRW_mul_inv α x)

theorem expFLRW_isMetricOn (α : ℝ) : IsMetricOn (expFLRW (d := d) α) univ where
  isOpen := isOpen_univ
  smooth a b := by
    change ContDiffOn ℝ ∞ (fun x : Fin d → ℝ => Real.exp (2 * α * x 0) * minkowskiDiag a b) univ
    have h0 : ContDiff ℝ ∞ (fun x : Fin d → ℝ => x 0) :=
      (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ).contDiff
    exact ((Real.contDiff_exp.comp (contDiff_const.mul h0)).mul contDiff_const).contDiffOn
  symm x _ := by
    ext a b
    simp [expFLRW, minkowskiMat, minkowskiDiag_symm b a]
  det_ne_zero x _ := by
    have h := congrArg Matrix.det (expFLRW_mul_inv α x)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h

theorem expFLRW_isLorentzianMetricAt (hd2 : 2 ≤ d) (α : ℝ) (x : Fin d → ℝ) :
    IsLorentzianMetricAt (expFLRW α) x := by
  have hsym : ∀ u v, matrixBilin (expFLRW α x) u v = matrixBilin (expFLRW α x) v u :=
    matrixBilin_symm ((expFLRW_isMetricOn α).symm x trivial)
  have hpos : Real.exp (-(α * x 0)) ≠ 0 := (Real.exp_pos _).ne'
  let scale : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) (Real.exp (-(α * x 0))) hpos
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).map scale
  refine ⟨hsym, d, inferInstance, hd2, ⟨⟨b, fun i j => ?_⟩⟩⟩
  simp only [b, Module.Basis.map_apply, scale, LinearEquiv.smulOfNeZero_apply,
    Pi.basisFun_apply, matrixBilin_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, single_dot_mulVec_single, expFLRW, Matrix.smul_apply, minkowskiMat,
    Matrix.of_apply]
  have hexp : Real.exp (-(α * x 0)) * (Real.exp (-(α * x 0)) * Real.exp (2 * α * x 0)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : -(α * x 0) + (-(α * x 0) + 2 * α * x 0) = 0 := by ring
    rw [h0, Real.exp_zero]
  linear_combination minkowskiDiag i j * hexp

theorem expFLRW_nonconstant {α : ℝ} (hα : α ≠ 0) {x y : Fin d → ℝ} (hxy : x 0 ≠ y 0) :
    expFLRW α x ≠ expFLRW α y := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [expFLRW, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
    minkowskiDiag, ↓reduceIte, mul_neg, mul_one, neg_inj] at h00
  have heq := Real.exp_injective h00
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  exact hxy (mul_left_cancel₀ h2α (by linarith))

theorem pd_exp_time (α : ℝ) (e : Fin d) (x : Fin d → ℝ) :
    pd e (fun y : Fin d → ℝ => Real.exp (2 * α * y 0)) x =
      if e = 0 then 2 * α * Real.exp (2 * α * x 0) else 0 := by
  have hlin : HasFDerivAt (fun y : Fin d → ℝ => 2 * α * y 0)
      ((2 * α) • (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ)) x :=
    (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul (2 * α)
  have hexp : HasFDerivAt (fun y : Fin d → ℝ => Real.exp (2 * α * y 0))
      (Real.exp (2 * α * x 0) •
        ((2 * α) • (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ))) x :=
    hlin.exp
  rw [pd, hexp.fderiv]
  change Real.exp (2 * α * x 0) * ((2 * α) * ((Pi.single e (1 : ℝ) : Fin d → ℝ) 0)) = _
  by_cases h : e = 0
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte]
    ring
  · simp [h]

theorem pd_expFLRW (α : ℝ) (e b c : Fin d) (x : Fin d → ℝ) :
    pd e (fun y => expFLRW α y b c) x =
      (if e = 0 then 2 * α * Real.exp (2 * α * x 0) else 0) * minkowskiDiag b c := by
  have hdiff : DifferentiableAt ℝ (fun y : Fin d → ℝ => Real.exp (2 * α * y 0)) x :=
    ((Real.contDiff_exp.comp (contDiff_const.mul
      (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ).contDiff)).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) x)
  change pd e (fun y => Real.exp (2 * α * y 0) * minkowskiDiag b c) x = _
  rw [pd_mul hdiff (differentiableAt_const _), pd_const, mul_zero, add_zero, pd_exp_time]

def expFLRWChristoffel (α : ℝ) (a b c : Fin d) : ℝ :=
  α * ((if b = 0 then (if a = c then (1 : ℝ) else 0) else 0) +
       (if c = 0 then (if a = b then (1 : ℝ) else 0) else 0) +
       (if a = 0 then minkowskiDiag b c else 0))

theorem christoffel_expFLRW (α : ℝ) (a b c : Fin d) :
    christoffel (expFLRW α) a b c = fun _ => expFLRWChristoffel α a b c := by
  ext x
  unfold christoffel
  rw [expFLRW_inv]
  simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
    pd_expFLRW]
  rw [Finset.sum_eq_single a]
  · have hexp : Real.exp (-(2 * α * x 0)) * Real.exp (2 * α * x 0) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hite : ∀ (p : Prop) [Decidable p],
        (if p then 2 * α * Real.exp (2 * α * x 0) else 0) =
          (if p then (1 : ℝ) else 0) * (2 * α * Real.exp (2 * α * x 0)) := fun p _ => by
      split_ifs <;> ring
    have hfactor : ∀ c1 c2 c3 u v w : ℝ,
        1 / 2 * (Real.exp (-(2 * α * x 0)) * minkowskiDiag a a *
          (c1 * (2 * α * Real.exp (2 * α * x 0)) * u +
           c2 * (2 * α * Real.exp (2 * α * x 0)) * v -
           c3 * (2 * α * Real.exp (2 * α * x 0)) * w)) =
        α * minkowskiDiag a a * (c1 * u + c2 * v - c3 * w) := fun c1 c2 c3 u v w => by
      linear_combination α * minkowskiDiag a a * (c1 * u + c2 * v - c3 * w) * hexp
    rw [hite (b = 0), hite (c = 0), hite (a = 0), hfactor]
    unfold expFLRWChristoffel minkowskiDiag
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        by_cases hc : c = 0
        · subst hc; simp
        · simp [hc, Ne.symm hc]
      · by_cases hc : c = 0
        · subst hc; simp [hb, Ne.symm hb]
        · by_cases hbc : b = c
          · subst hbc; simp [hb]
          · simp [hb, hc, hbc]
    · by_cases hb : b = 0
      · subst hb
        by_cases hc : c = 0
        · subst hc; simp [ha, Ne.symm ha]
        · by_cases hac : a = c
          · subst hac; simp [ha]
          · simp [ha, hc, hac, Ne.symm hac]
      · by_cases hc : c = 0
        · subst hc
          by_cases hab : a = b
          · subst hab; simp [ha]
          · simp [ha, hab, Ne.symm ha, Ne.symm hab]
        · simp [ha, hb, hc]
  · intro j _ hja
    simp [minkowskiDiag, Ne.symm hja]
  · simp

theorem ricciMatrix_expFLRW (α : ℝ) (x : Fin d → ℝ) :
    ricciMatrix (expFLRW α) x =
      Matrix.of fun b c =>
        if b = c then (if b = 0 then 0 else ((d : ℝ) - 2) * α ^ 2) else 0 := by
  ext b c
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, christoffel_expFLRW, pd_const,
    sub_self, zero_add]
  have hsum1 : ∑ a : Fin d, ∑ e : Fin d,
      expFLRWChristoffel α a a e * expFLRWChristoffel α e c b =
      (d : ℝ) * α * expFLRWChristoffel α 0 c b := by
    rw [Finset.sum_comm]
    have hinner : ∀ e : Fin d, ∑ a : Fin d, expFLRWChristoffel α a a e =
        if e = 0 then (d : ℝ) * α else 0 := by
      intro e
      by_cases he : e = 0
      · subst he
        have hterm : ∀ a : Fin d, expFLRWChristoffel α a a 0 = α := fun a => by
          unfold expFLRWChristoffel minkowskiDiag
          by_cases ha : a = 0 <;> simp [ha]
        simp [hterm]
      · have hterm : ∀ a : Fin d, expFLRWChristoffel α a a e = 0 := fun a => by
          unfold expFLRWChristoffel minkowskiDiag
          by_cases ha : a = 0 <;> simp [ha, he, Ne.symm he]
        simp [he, hterm]
    rw [Finset.sum_eq_single (0 : Fin d)]
    · rw [← Finset.sum_mul, hinner 0, ite_eq_left rfl]
    · intro e _ he
      rw [← Finset.sum_mul, hinner e, ite_eq_right he, zero_mul]
    · simp
  have hsum2 : ∑ a : Fin d, ∑ e : Fin d,
      expFLRWChristoffel α a c e * expFLRWChristoffel α e a b =
      if b = c then (if b = 0 then (d : ℝ) * α ^ 2 else 2 * α ^ 2) else 0 := by
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc
        have hrow : ∀ a : Fin d, ∑ e : Fin d,
            expFLRWChristoffel α a 0 e * expFLRWChristoffel α e a 0 = α ^ 2 := by
          intro a
          rw [Finset.sum_eq_single a]
          · unfold expFLRWChristoffel minkowskiDiag
            by_cases ha : a = 0 <;> simp [ha] <;> ring
          · intro e _ hea
            unfold expFLRWChristoffel minkowskiDiag
            by_cases ha : a = 0
            · subst ha; simp [hea, Ne.symm hea]
            · by_cases he : e = 0
              · subst he; simp [ha, Ne.symm ha]
              · simp [ha, he, hea, Ne.symm hea]
          · simp
        simp [hrow]
      · have hrow : ∀ a : Fin d, ∑ e : Fin d,
            expFLRWChristoffel α a c e * expFLRWChristoffel α e a 0 = 0 := by
          intro a
          refine Finset.sum_eq_zero fun e _ => ?_
          unfold expFLRWChristoffel minkowskiDiag
          by_cases ha : a = 0
          · subst ha
            by_cases he : e = 0
            · subst he; simp [hc, Ne.symm hc]
            · simp [he, hc]
          · by_cases he : e = 0
            · subst he; simp [ha, hc, Ne.symm ha]
            · simp [ha, he, hc]
        simp [Ne.symm hc, hrow]
    · by_cases hc : c = 0
      · subst hc
        have hrow : ∀ a : Fin d, ∑ e : Fin d,
            expFLRWChristoffel α a 0 e * expFLRWChristoffel α e a b = 0 := by
          intro a
          refine Finset.sum_eq_zero fun e _ => ?_
          unfold expFLRWChristoffel minkowskiDiag
          by_cases ha : a = 0
          · subst ha
            by_cases he : e = 0
            · subst he; simp [hb, Ne.symm hb]
            · simp [he, hb, Ne.symm he]
          · by_cases he : e = 0
            · subst he; simp [ha, hb]
            · simp [ha, he, hb]
        simp [hb, hrow]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
        have h0 : ∑ e : Fin d, expFLRWChristoffel α 0 c e * expFLRWChristoffel α e 0 b =
            if b = c then α ^ 2 else 0 := by
          rw [Finset.sum_eq_single c]
          · unfold expFLRWChristoffel minkowskiDiag
            by_cases hbc : b = c
            · subst hbc; simp [hb]; ring
            · simp [hb, hc, hbc, eq_comm]
          · intro e _ hec
            unfold expFLRWChristoffel minkowskiDiag
            simp [hc, Ne.symm hc, Ne.symm hec]
          · simp
        have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin d), ∑ e : Fin d,
            expFLRWChristoffel α a c e * expFLRWChristoffel α e a b =
            if b = c then α ^ 2 else 0 := by
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single (0 : Fin d)]
            · unfold expFLRWChristoffel minkowskiDiag
              by_cases hbc : b = c
              · subst hbc; simp [hb]; ring
              · simp [hb, hc, hbc, eq_comm]
            · intro e _ he0
              unfold expFLRWChristoffel minkowskiDiag
              simp [hc, he0]
            · simp
          · intro a ha hac
            have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
            refine Finset.sum_eq_zero fun e _ => ?_
            unfold expFLRWChristoffel minkowskiDiag
            by_cases he : e = 0 <;> simp [ha0, hc, he, hac]
          · intro hmem
            exact (hmem (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)).elim
        rw [h0, hrest]
        by_cases hbc : b = c
        · subst hbc
          simp [hb]
          ring
        · simp [hbc]
  simp only [Finset.sum_sub_distrib, hsum1, hsum2]
  unfold expFLRWChristoffel minkowskiDiag
  by_cases hbc : b = c
  · subst hbc
    by_cases hb : b = 0 <;> simp [hb] <;> ring
  · by_cases hb : b = 0
    · subst hb; simp [hbc, Ne.symm hbc]
    · by_cases hc : c = 0
      · subst hc; simp [hb, Ne.symm hb]
      · simp [hb, hc, hbc, Ne.symm hbc]

theorem scalarCurvature_expFLRW (α : ℝ) (x : Fin d → ℝ) :
    scalarCurvature (expFLRW α) x =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * α ^ 2 * Real.exp (-(2 * α * x 0)) := by
  have hric : ∀ b c, ricci (expFLRW α) b c x =
      if b = c then (if b = 0 then 0 else ((d : ℝ) - 2) * α ^ 2) else 0 := fun b c =>
    congrFun (congrFun (ricciMatrix_expFLRW α x) b) c
  unfold scalarCurvature
  rw [expFLRW_inv]
  simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply, hric]
  have hinner : ∀ b : Fin d, ∑ c : Fin d,
      Real.exp (-(2 * α * x 0)) * minkowskiDiag b c *
        (if b = c then if b = 0 then 0 else ((d : ℝ) - 2) * α ^ 2 else 0) =
      if b = 0 then 0 else Real.exp (-(2 * α * x 0)) * (((d : ℝ) - 2) * α ^ 2) := by
    intro b
    rw [Finset.sum_eq_single b]
    · by_cases hb : b = 0 <;> simp [hb, minkowskiDiag]
    · intro c _ hcb
      simp [Ne.symm hcb]
    · simp
  simp only [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
    ite_eq_left rfl, zero_add]
  have hsum : ∑ b ∈ Finset.univ.erase (0 : Fin d),
      (if b = 0 then (0 : ℝ) else Real.exp (-(2 * α * x 0)) * (((d : ℝ) - 2) * α ^ 2)) =
      ∑ _b ∈ Finset.univ.erase (0 : Fin d),
        Real.exp (-(2 * α * x 0)) * (((d : ℝ) - 2) * α ^ 2) :=
    Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.1 hb).1
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)),
    Finset.card_fin, nsmul_eq_mul]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    exact Nat.cast_sub hd1
  rw [hcast]
  ring

def coastingFluid (α c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun b e =>
    if b = e then
      if b = 0 then ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * α ^ 2 / c
      else -(((d : ℝ) - 2) * ((d : ℝ) - 3) / 2 * α ^ 2 / c)
    else 0

theorem expFLRW_einstein_tensor_eq {α c : ℝ} (hc : c ≠ 0) (x : Fin d → ℝ) :
    ricciMatrix (expFLRW α) x - (scalarCurvature (expFLRW α) x / 2) • expFLRW α x =
      c • coastingFluid α c := by
  rw [ricciMatrix_expFLRW, scalarCurvature_expFLRW]
  ext a b
  have hexp : Real.exp (-(2 * α * x 0)) * Real.exp (2 * α * x 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, expFLRW,
    minkowskiMat, coastingFluid, minkowskiDiag]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte]
      have h1 : (((d : ℝ) - 1) * ((d : ℝ) - 2) * α ^ 2 * Real.exp (-(2 * α * x 0)) / 2) *
          (Real.exp (2 * α * x 0) * -1) = -(((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * α ^ 2) := by
        linear_combination -(((d : ℝ) - 1) * ((d : ℝ) - 2) * α ^ 2 / 2) * hexp
      rw [h1]
      field_simp
      ring
    · simp only [ha, ↓reduceIte]
      have h1 : (((d : ℝ) - 1) * ((d : ℝ) - 2) * α ^ 2 * Real.exp (-(2 * α * x 0)) / 2) *
          (Real.exp (2 * α * x 0) * 1) = ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * α ^ 2 := by
        linear_combination (((d : ℝ) - 1) * ((d : ℝ) - 2) * α ^ 2 / 2) * hexp
      rw [h1]
      field_simp
      ring
  · simp [hab]

theorem coastingFluid_conserved {α c : ℝ} (hc : c ≠ 0) (e : Fin d) (x : Fin d → ℝ) :
    divergence (expFLRW α) (fun _ => coastingFluid α c) e x = 0 := by
  have hg := expFLRW_isMetricOn (d := d) α
  have hT : Smooth univ (fun _ : Fin d → ℝ => coastingFluid α c) := fun _ _ => contDiffOn_const
  have hEq : ∀ y ∈ (univ : Set (Fin d → ℝ)),
      ricciMatrix (expFLRW α) y =
        c • coastingFluid α c + (scalarCurvature (expFLRW α) y / 2) • expFLRW α y := by
    intro y _
    have h := expFLRW_einstein_tensor_eq (d := d) (α := α) hc y
    rw [← h]
    abel
  have hfg : Smooth univ fun y => (scalarCurvature (expFLRW α) y / 2) • expFLRW α y :=
    fun a b => (hg.smooth_scalarCurvature.div_const 2).mul (hg.smooth a b)
  have hb := contracted_bianchi hg (mem_univ x) e
  rw [divergence_congr_dim hg.isOpen hEq (mem_univ x) e,
    divergence_smul_add_dim hg hT hfg c (mem_univ x) e,
    divergence_smul_metric hg (mem_univ x) e] at hb
  have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature (mem_univ x)
  have hdiv2 : pd e (fun y => scalarCurvature (expFLRW (d := d) α) y / 2) x =
      1 / 2 * pd e (scalarCurvature (expFLRW (d := d) α)) x := by
    have hfun : (fun y => scalarCurvature (expFLRW (d := d) α) y / 2) =
        fun y => (1 / 2 : ℝ) * scalarCurvature (expFLRW (d := d) α) y := by
      ext y; ring
    rw [hfun, pd_const_mul (1 / 2) hdR]
  rw [hdiv2] at hb
  have hzero : c * divergence (expFLRW α) (fun _ => coastingFluid α c) e x = 0 := by linarith
  exact (mul_eq_zero.1 hzero).resolve_left hc

theorem expFLRW_curved_null_to_tensor_witness (hd3 : 3 ≤ d) {α c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) :
    (∀ x y : Fin d → ℝ, x 0 ≠ y 0 → expFLRW α x ≠ expFLRW α y) ∧
    (∀ x : Fin d → ℝ, scalarCurvature (expFLRW α) x ≠ 0) ∧
    (∀ x : Fin d → ℝ, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (expFLRW α x *ᵥ k) = 0 →
        k ⬝ᵥ (ricciMatrix (expFLRW α) x *ᵥ k) = c * (k ⬝ᵥ (coastingFluid α c *ᵥ k))) ∧
    (∀ x : Fin d → ℝ,
      (scalarCurvature (expFLRW α) x -
        c * ∑ a : Fin d, raise (expFLRW α) (fun _ => coastingFluid α c) x a a) / (d : ℝ) =
        ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * α ^ 2 * Real.exp (-(2 * α * x 0))) := by
  have hd2 : 2 ≤ d := by omega
  have hnull : ∀ x : Fin d → ℝ, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (expFLRW α x *ᵥ k) = 0 →
        k ⬝ᵥ (ricciMatrix (expFLRW α) x *ᵥ k) = c * (k ⬝ᵥ (coastingFluid α c *ᵥ k)) := by
    intro x k hk
    have h := congrArg (fun M => k ⬝ᵥ (M *ᵥ k)) (expFLRW_einstein_tensor_eq (d := d) (α := α) hc x)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hk, mul_zero, sub_zero] at h
    exact h
  refine ⟨fun x y hxy => expFLRW_nonconstant hα hxy, fun x => ?_, hnull, fun x => ?_⟩
  · rw [scalarCurvature_expFLRW]
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hd2' : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2') (pow_ne_zero 2 hα)) (Real.exp_pos _).ne'
  · have hTsymm : ∀ y ∈ (univ : Set (Fin d → ℝ)),
        (coastingFluid (d := d) α c)ᵀ = coastingFluid α c := by
      intro y _
      ext a b
      simp only [Matrix.transpose_apply, coastingFluid, Matrix.of_apply]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    obtain ⟨⟨f, hf_eq, hf_uniq⟩, hf_form⟩ :=
      curved_pointwise_einstein_form (expFLRW_isMetricOn α)
        (fun y _ => expFLRW_isLorentzianMetricAt hd2 α y) hTsymm c
        (fun y _ k hk => hnull y k hk) x (mem_univ x)
    have hf_std : ricciMatrix (expFLRW α) x =
        c • coastingFluid α c + (scalarCurvature (expFLRW α) x / 2) • expFLRW α x := by
      have h := expFLRW_einstein_tensor_eq (d := d) (α := α) hc x
      rw [← h]
      abel
    have h1 := hf_uniq _ hf_form
    have h2 := hf_uniq _ hf_std
    rw [h1, ← h2, scalarCurvature_expFLRW]
    ring

end CurvedMetricWitness

end PhysProof.CurvedNullToTensor

namespace PhysProof.CurvedNullToTensor
assert_no_sorry hasLorentzianSignature_iff_isLorentzForm
assert_no_sorry metricTrace_eq_orthonormal_sum
assert_no_sorry metricTrace_matrixBilin
assert_no_sorry null_to_tensor_general
assert_no_sorry null_to_tensor_unique_trace
assert_no_sorry trace_reversal_of_einstein_form
assert_no_sorry dim_two_einstein_tensor_traceless
assert_no_sorry dim_ge_three_lorentzian_scale_pos
assert_no_sorry dim_two_null_cone_sign_ambiguity
assert_no_sorry euclidean_null_to_tensor_fails
assert_no_sorry curved_pointwise_einstein_form
assert_no_sorry curved_einstein_equation_of_null_and_conservation
assert_no_sorry curved_trace_reversed_einstein
assert_no_sorry expFLRW_curved_null_to_tensor_witness
assert_pure_kernel hasLorentzianSignature_iff_isLorentzForm
assert_pure_kernel metricTrace_eq_orthonormal_sum
assert_pure_kernel metricTrace_matrixBilin
assert_pure_kernel null_to_tensor_general
assert_pure_kernel null_to_tensor_unique_trace
assert_pure_kernel trace_reversal_of_einstein_form
assert_pure_kernel dim_two_einstein_tensor_traceless
assert_pure_kernel dim_ge_three_lorentzian_scale_pos
assert_pure_kernel dim_two_null_cone_sign_ambiguity
assert_pure_kernel euclidean_null_to_tensor_fails
assert_pure_kernel curved_pointwise_einstein_form
assert_pure_kernel curved_einstein_equation_of_null_and_conservation
assert_pure_kernel curved_trace_reversed_einstein
assert_pure_kernel expFLRW_curved_null_to_tensor_witness
end PhysProof.CurvedNullToTensor

