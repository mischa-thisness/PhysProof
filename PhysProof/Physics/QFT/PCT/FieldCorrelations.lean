import PhysProof.Physics.QFT.PCT.ComplexBoost
import PhysProof.Physics.QFT.Reconstruction.EnergyDamping
import PhysProof.Physics.QFT.Reconstruction.Locality
import PhysProof.Physics.QFT.Reconstruction.WightmanTheory

/-! Correlations in the Forward Tube — Vacuum expectation values of a finite field multiplet are boundary values of functions holomorphic in the forward tube, by the spectral condition. -/

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap
open GNS hiding Pt

abbrev Vec (ι : Type*) : Type _ := ι → ℂ
abbrev Op (ι : Type*) [Fintype ι] : Type _ := Vec ι →L[ℂ] Vec ι

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Sys (ι : Type*) [Fintype ι] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  D : Submodule ℂ H
  Ω : D
  φ : Vec ι →ₗ[ℂ] 𝓢(Pt, ℂ) →ₗ[ℂ] D →ₗ[ℂ] D
  U : PoincareCover → H →L[ℂ] H
  unitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ
  U_mul : ∀ g h, U (g * h) = U g * U h
  U_one : U 1 = 1
  invariant : ∀ g, U g Ω = Ω
  mem : ∀ g (x : D), U g x ∈ D
  ρ : SL2C →* Op ι
  b : ℂ → Op ι
  b_diff : Differentiable ℂ b
  b_real : ∀ t : ℝ, b t = ρ (zBoost t)
  star : Vec ι →ₛₗ[starRingEnd ℂ] Vec ι
  adj : ∀ v f (ψ χ : D), ⟪(φ v f ψ : H), χ⟫_ℂ = ⟪(ψ : H), φ (star v) f.conj χ⟫_ℂ
  star_star : ∀ v, star (star v) = v
  cont : ∀ v (ψ χ : D), Continuous fun f => ⟪(ψ : H), φ v f χ⟫_ℂ
  cov : ∀ g v f (χ : D), U g (φ v f χ) = φ (ρ g.2 v) (actOne g f) ⟨U g χ, mem g χ⟩
  local' : ∀ v w f h, (∀ x y, f x ≠ 0 → h y ≠ 0 → Spacelike x y) →
    ∀ χ, φ v f (φ w h χ) = φ w h (φ v f χ)
  spec : ∀ (x y : H) (χ : 𝓢(Pt, ℂ)), (∀ p ∈ forwardLightCone, χ p = 0) →
    ∫ a, CommutingGroups.hat χ a * ⟪x, U (GNS.shift a) y⟫_ℂ = 0
  inj : ∀ v, φ v = 0 → v = 0
  cyclic : Dense (Submodule.span ℂ (Set.range fun l : List (Vec ι × 𝓢(Pt, ℂ)) =>
    ((l.foldr (fun p y => φ p.1 p.2 y) Ω : D) : H)) : Set H)

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace Sys

variable (S : Sys ι H)

def run (l : List (Vec ι × 𝓢(Pt, ℂ))) (x : S.D) : S.D := l.foldr (fun p y => S.φ p.1 p.2 y) x

theorem run_cons (p : Vec ι × 𝓢(Pt, ℂ)) (l : List (Vec ι × 𝓢(Pt, ℂ))) (x : S.D) :
    S.run (p :: l) x = S.φ p.1 p.2 (S.run l x) := rfl

theorem run_append (l r : List (Vec ι × 𝓢(Pt, ℂ))) (x : S.D) :
    S.run (l ++ r) x = S.run l (S.run r x) := List.foldr_append

def wd (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) : S.D :=
  S.run (List.ofFn fun i => (v i, f i)) S.Ω

theorem wd_zero (v : Fin 0 → Vec ι) (f : Fin 0 → 𝓢(Pt, ℂ)) : S.wd 0 v f = S.Ω := rfl

theorem wd_succ (n : ℕ) (v : Fin (n + 1) → Vec ι) (f : Fin (n + 1) → 𝓢(Pt, ℂ)) :
    S.wd (n + 1) v f = S.φ (v 0) (f 0) (S.wd n (fun i => v i.succ) fun i => f i.succ) := by
  rw [wd, List.ofFn_succ]
  rfl

theorem adj' (v : Vec ι) (f : 𝓢(Pt, ℂ)) (ψ χ : S.D) :
    ⟪(ψ : H), S.φ v f χ⟫_ℂ = ⟪(S.φ (S.star v) f.conj ψ : H), χ⟫_ℂ := by
  rw [S.adj, S.star_star]
  congr 4
  exact SchwartzMap.ext fun x => (Complex.conj_conj (f x)).symm

theorem exists_adjoint (l : List (Vec ι × 𝓢(Pt, ℂ))) (ψ : S.D) :
    ∃ ψ' : S.D, ∀ x : S.D, ⟪(ψ : H), S.run l x⟫_ℂ = ⟪(ψ' : H), x⟫_ℂ := by
  induction l generalizing ψ with
  | nil => exact ⟨ψ, fun _ => rfl⟩
  | cons p l ih =>
    obtain ⟨ψ', h⟩ := ih (S.φ (S.star p.1) p.2.conj ψ)
    exact ⟨ψ', fun x => by rw [run_cons, S.adj', h]⟩

theorem wd_update (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) (i : Fin n) :
    ∃ L : Vec ι →ₗ[ℂ] 𝓢(Pt, ℂ) →ₗ[ℂ] S.D,
      (∀ u g, S.wd n (Function.update v i u) (Function.update f i g) = L u g) ∧
        ∀ u (ψ : S.D), Continuous fun g => ⟪(ψ : H), L u g⟫_ℂ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      refine ⟨S.φ.compr₂ (LinearMap.applyₗ (S.wd n (fun i => v i.succ) fun i => f i.succ)),
        fun u g => ?_, fun u ψ => S.cont u ψ _⟩
      rw [wd_succ, Function.update_self, Function.update_self]
      simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
      rfl
    | succ i =>
      obtain ⟨L, h1, h2⟩ := ih (fun i => v i.succ) (fun i => f i.succ) i
      refine ⟨L.compr₂ (S.φ (v 0) (f 0)), fun u g => ?_, fun u ψ => ?_⟩
      · rw [wd_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm,
          Function.update_of_ne (Fin.succ_ne_zero _).symm]
        have h3 : ∀ {X : Type _} (w : Fin (n + 1) → X) (u : X),
            (fun j : Fin n => Function.update w i.succ u j.succ) =
              Function.update (fun j => w j.succ) i u := fun w u => by
          funext j
          by_cases h : j = i
          · subst h; simp
          · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Fin.succ_injective _ h')]
        rw [LinearMap.compr₂_apply, ← h1]
        congr 2
        · exact h3 v u
        · exact Function.update_comp_eq_of_injective' f (Fin.succ_injective _) i g
      · simp only [LinearMap.compr₂_apply, S.adj']
        exact h2 u _

theorem wd_update_right (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) (i : Fin n) :
    ∃ L : 𝓢(Pt, ℂ) →ₗ[ℂ] S.D, (∀ g, S.wd n v (Function.update f i g) = L g) ∧
      Continuous fun g => ⟪(S.Ω : H), L g⟫_ℂ := by
  obtain ⟨L, h1, h2⟩ := S.wd_update n v f i
  refine ⟨L (v i), fun g => ?_, h2 _ _⟩
  rw [← h1, Function.update_eq_self]

theorem wd_update_left (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) (i : Fin n) :
    ∃ L : Vec ι →ₗ[ℂ] S.D, ∀ u, S.wd n (Function.update v i u) f = L u := by
  obtain ⟨L, h1, -⟩ := S.wd_update n v f i
  refine ⟨L.flip (f i), fun u => ?_⟩
  rw [LinearMap.flip_apply, ← h1, Function.update_eq_self]

theorem exists_W (n : ℕ) (v : Fin n → Vec ι) :
    ∃ W : NTest n →L[ℂ] ℂ, ∀ f, W (SchwartzMap.productTensor f) = ⟪(S.Ω : H), S.wd n v f⟫_ℂ := by
  let Φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => 𝓢(Pt, ℂ)) ℂ :=
    { toFun := fun f => ⟪(S.Ω : H), S.wd n v f⟫_ℂ
      map_update_add' := fun {inst} f i x y => by
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        obtain ⟨L, h1, -⟩ := S.wd_update_right n v f i
        simp only [h1, map_add, Submodule.coe_add, inner_add_right]
      map_update_smul' := fun {inst} f i c x => by
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        obtain ⟨L, h1, -⟩ := S.wd_update_right n v f i
        simp only [h1, map_smul, Submodule.coe_smul, inner_smul_right]
        rfl }
  obtain ⟨Ψ, hΨ⟩ := _root_.exists_continuousMultilinear_ofSeparatelyContinuous (d := 3) Φ
    fun i f => by
      obtain ⟨L, h1, h2⟩ := S.wd_update_right n v f i
      refine h2.congr fun g => ?_
      rw [← h1]
      rfl
  obtain ⟨W, hW, -⟩ := GaussianField.schwartz_nuclear_extension 3 n Ψ
  refine ⟨W, fun f => ?_⟩
  rw [← show GaussianField.complexProductTensor f = SchwartzMap.productTensor f from
    SchwartzMap.ext fun x => by
      rw [GaussianField.complexProductTensor_apply, SchwartzMap.productTensor_apply], hW, hΨ]
  rfl

def W (n : ℕ) (v : Fin n → Vec ι) : NTest n →L[ℂ] ℂ := (S.exists_W n v).choose

theorem W_prod (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) :
    S.W n v (SchwartzMap.productTensor f) = ⟪(S.Ω : H), S.wd n v f⟫_ℂ :=
  (S.exists_W n v).choose_spec f

theorem ext_prod {n : ℕ} {A B : NTest n →L[ℂ] ℂ}
    (h : ∀ f, A (SchwartzMap.productTensor f) = B (SchwartzMap.productTensor f)) : A = B :=
  sub_eq_zero.mp (functional_eq_zero n (A - B) fun f => by
    rw [_root_.sub_apply, h, sub_self])

def vecMulti (n : ℕ) (f : NTest n) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Vec ι) ℂ where
  toFun v := S.W n v f
  map_update_add' := fun {inst} v i x y => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    refine congrArg (fun A : NTest n →L[ℂ] ℂ => A f) (a₂ := S.W n _ + S.W n _) ?_
    refine ext_prod fun f => ?_
    obtain ⟨L, h1⟩ := S.wd_update_left n v f i
    simp only [_root_.add_apply, W_prod, h1, map_add, Submodule.coe_add, inner_add_right]
  map_update_smul' := fun {inst} v i c x => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    refine congrArg (fun A : NTest n →L[ℂ] ℂ => A f) (a₂ := c • S.W n _) ?_
    refine ext_prod fun f => ?_
    obtain ⟨L, h1⟩ := S.wd_update_left n v f i
    simp only [_root_.smul_apply, W_prod, h1, map_smul, Submodule.coe_smul, inner_smul_right,
      smul_eq_mul]

theorem W_expand [DecidableEq ι] (n : ℕ) (v : Fin n → Vec ι) (f : NTest n) :
    S.W n v f = ∑ α : Fin n → ι, (∏ i, v i (α i)) * S.W n (fun i => Pi.single (α i) 1) f := by
  have h : v = fun i => ∑ j, v i j • (Pi.single j 1 : Vec ι) := funext fun i => by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  refine ((S.vecMulti n f).map_sum fun i j => v i j • (Pi.single j 1 : Vec ι)).trans ?_
  exact Finset.sum_congr rfl fun α _ => (S.vecMulti n f).map_smul_univ _ _

theorem U_run (g : PoincareCover) (l : List (Vec ι × 𝓢(Pt, ℂ))) :
    S.U g (S.run l S.Ω) = S.run (l.map fun p => (S.ρ g.2 p.1, actOne g p.2)) S.Ω := by
  induction l with
  | nil => exact S.invariant g
  | cons p l ih =>
    rw [run_cons, S.cov, List.map_cons, run_cons]
    congr 3

theorem W_cov (n : ℕ) (g : PoincareCover) (v : Fin n → Vec ι) (f : NTest n) :
    S.W n v f = S.W n (fun i => S.ρ g.2 (v i)) (act g n f) := by
  refine congrArg (fun A : NTest n →L[ℂ] ℂ => A f)
    (a₂ := S.W n (fun i => S.ρ g.2 (v i)) ∘L act g n) (ext_prod fun f => ?_)
  have h : act g n (SchwartzMap.productTensor f) =
      SchwartzMap.productTensor fun i => actOne g (f i) := SchwartzMap.ext fun x => by
    rw [act_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
    rfl
  rw [ContinuousLinearMap.comp_apply, h, W_prod, W_prod, ← S.unitary g, S.invariant, wd, U_run,
    List.map_ofFn]
  rfl

theorem wd_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ))
    (h : ∀ i j, i ≠ j → ∀ x y, f i x ≠ 0 → f j y ≠ 0 → Spacelike x y) :
    S.wd n (fun i => v (σ i)) (fun i => f (σ i)) = S.wd n v f := by
  have hp : (List.ofFn fun i => (v (σ i), f (σ i))).Perm (List.ofFn fun i => (v i, f i)) :=
    Equiv.Perm.ofFn_comp_perm σ fun i => (v i, f i)
  refine hp.foldr_eq' (fun x hx y hy z => ?_) _
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  by_cases hij : σ i = σ j
  · simp only [hij]
  · exact (S.local' _ _ _ _ (h _ _ fun h => hij h.symm) z)

end Sys

end PhysProof.PCT

end

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap
open GNS hiding Pt

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem four_eq {N : ℕ} (f : NTest N) (p : Fl N) :
    four N f p = ∫ x : Fin N → Pt,
      Complex.exp (Complex.I * ∑ i, ∑ μ, (x i μ : ℂ) * (p (ix i μ) : ℂ)) * f x := by
  rw [four, ContinuousLinearMap.comp_apply, ← physicsFourierFlatCLM_integral,
    integral_flatten_change_of_variables N (3 + 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show Complex.exp (Complex.I * ∑ i, (fl N x i : ℂ) * (p i : ℂ)) * f ((fl N).symm (fl N x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, sum_ix]
  simp only [fl_ix]

def lz (A : SL2C) : PoincareCover := (0, A)

abbrev mat (A : SL2C) : Matrix (Fin 4) (Fin 4) ℝ := (sl2c_to_lorentz A).val

def move (M : Matrix (Fin 4) (Fin 4) ℝ) {n : ℕ} (z : Fin n → CPt) : Fin n → CPt :=
  fun i μ => ∑ ν, (M μ ν : ℂ) * z i ν

def pull (M : Matrix (Fin 4) (Fin 4) ℝ) {n : ℕ} (p : Fl n) : Fl n :=
  fl n fun i ν => ∑ μ, M μ ν * p (ix i μ)

theorem four_comp {N : ℕ} (L : Pt ≃L[ℝ] Pt) (hL : MeasurePreserving L)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : ∀ x μ, x μ = ∑ ν, M μ ν * L x ν) (f g : NTest N)
    (hg : ∀ x, g x = f fun i => L (x i)) (p : Fl N) : four N g p = four N f (pull M p) := by
  let E : (Fin N → Pt) ≃L[ℝ] (Fin N → Pt) := ContinuousLinearEquiv.piCongrRight fun _ => L
  have hE : MeasurePreserving (fun x : Fin N → Pt => fun i => L (x i)) :=
    volume_preserving_pi fun _ => hL
  rw [four_eq, four_eq]
  refine Eq.trans ?_ (hE.integral_comp E.toHomeomorph.measurableEmbedding _)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine congrArg₂ (· * ·) (congrArg Complex.exp (congrArg (Complex.I * ·) ?_)) (hg x)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pull, fl_ix]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hM (x i) μ]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem four_act {N : ℕ} (A : SL2C) (f : NTest N) (p : Fl N) :
    four N (act (lz A) N f) p = four N f (pull (mat A) p) := by
  have h1 : |((sl2c_to_lorentz A)⁻¹).val.det| = 1 := by
    rw [((sl2c_to_lorentz A)⁻¹).prop.2.1, abs_one]
  refine four_comp (lorentzEquiv (sl2c_to_lorentz A)) (Bridge.measurePreserving_mulVec h1) _
    (fun x μ => ?_) f _ (fun x => ?_) p
  · exact (congrFun ((lorentzEquiv (sl2c_to_lorentz A)).symm_apply_apply x) μ).symm
  · rw [act_apply]
    refine congrArg f (funext fun i => ?_)
    show lorentzEquiv (sl2c_to_lorentz A) (x i - 0) = _
    rw [sub_zero]

namespace Sys

variable (S : Sys ι H)

theorem act_one_shift (a : Pt) (f : 𝓢(Pt, ℂ)) (x : Pt) : actOne (GNS.shift a) f x = f (x - a) := by
  rw [actOne_apply]
  refine congrArg f ?_
  show lorentzAction (sl2c_to_lorentz 1)⁻¹ (x - a) = _
  rw [map_one, inv_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

theorem shifted (n : ℕ) (v : Fin n → Vec ι) (f : Fin n → 𝓢(Pt, ℂ)) (k : Fin n) (ψ : S.D) :
    ∃ x y : H, ∀ a : Pt, ⟪(ψ : H), S.wd n v fun i => if k ≤ i then actOne (GNS.shift a) (f i) else f i⟫_ℂ =
      ⟪x, S.U (GNS.shift a) y⟫_ℂ := by
  induction n generalizing ψ with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      refine ⟨ψ, S.wd (n + 1) v f, fun a => ?_⟩
      have h1 : S.ρ (GNS.shift a).2 = 1 := map_one S.ρ
      rw [wd, wd, U_run, List.map_ofFn, h1]
      simp only [Fin.zero_le, ite_true]
      rfl
    | succ k =>
      obtain ⟨x, y, h⟩ := ih (fun i => v i.succ) (fun i => f i.succ) k
        (S.φ (S.star (v 0)) (f 0).conj ψ)
      refine ⟨x, y, fun a => ?_⟩
      rw [← h, wd_succ, S.adj']
      simp only [Fin.succ_le_succ_iff]
      rw [ite_eq_right (by simp)]

def T (n : ℕ) (v : Fin n → Vec ι) : 𝓢(Fl n, ℂ) →L[ℂ] ℂ := S.W n v ∘L fourInv n

theorem T_eq_zero (n : ℕ) (v : Fin n → Vec ι) (φ : 𝓢(Fl n, ℂ))
    (hφ : ∀ p ∈ (gaps1 n).region, φ p = 0) : S.T n v φ = 0 := by
  refine (gaps1 n).eq_zero_of_vanishing _ (fun k => ?_) φ hφ
  refine vanishing_of_multiplier _ (tailWeight k) fun χ hχ φ => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun h => by
    subst h; exact k.elim0)
  have h1 := functional_eq_zero (m + 1) (S.T (m + 1) v ∘L
    SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom (tailWeight k) p)) ∘L four (m + 1)) fun f => by
      have h2 := averaged (S.W (m + 1) v) (tailWeight k) χ (SchwartzMap.productTensor f)
      obtain ⟨x, y, h⟩ := S.shifted (m + 1) v f k S.Ω
      have h3 : ∀ a, S.W (m + 1) v (shiftBy (fun i => tailWeight k i • a)
          (SchwartzMap.productTensor f)) = ⟪x, S.U (GNS.shift a) y⟫_ℂ := fun a => by
        rw [← h, ← W_prod]
        refine congrArg _ (SchwartzMap.ext fun x => ?_)
        rw [shiftBy_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, tailWeight]
        split_ifs with hi
        · rw [act_one_shift, one_smul]
        · rw [zero_smul, sub_zero]
      simp only [h3] at h2
      rw [S.spec x y χ hχ] at h2
      exact (mul_eq_zero.mp h2).resolve_left
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 Real.two_pi_pos.ne'))
  have h2 := congrArg (fun A : NTest (m + 1) →L[ℂ] ℂ => A (fourInv (m + 1) φ)) h1
  change S.T (m + 1) v (SchwartzMap.smulLeftCLM ℂ _ (four (m + 1) (fourInv (m + 1) φ))) = 0 at h2
  rwa [four_fourInv] at h2

theorem T_congr {n : ℕ} (v : Fin n → Vec ι) {φ ψ : 𝓢(Fl n, ℂ)}
    (h : ∀ p ∈ (gaps1 n).region, φ p = ψ p) : S.T n v φ = S.T n v ψ := by
  rw [← sub_eq_zero, ← map_sub]
  exact S.T_eq_zero n v _ fun p hp => by rw [_root_.sub_apply, h p hp, sub_self]

theorem T_four {n : ℕ} (v : Fin n → Vec ι) (f : NTest n) : S.T n v (four n f) = S.W n v f := by
  rw [T, ContinuousLinearMap.comp_apply, fourInv_four]

theorem supported (n : ℕ) (v : Fin n → Vec ι) :
    HasFourierSupportInDualCone (gaps1 n).cone (S.T n v) := by
  intro φ hφ
  exact S.T_eq_zero n v φ fun p hp => by
    by_contra h
    exact hφ p h ((gaps1 n).region_subset_dual hp)

def F (n : ℕ) (v : Fin n → Vec ι) (z : Fin n → CPt) : ℂ := S.T n v (psi (gaps1 n) (flC n z))

theorem F_eq (n : ℕ) (v : Fin n → Vec ι) (z : Fin n → CPt) :
    S.F n v z = fourierLaplaceExtMultiDim (gaps1 n).cone (gaps1 n).isOpen_cone
      (gaps1 n).convex_cone (gaps1 n).isCone_cone (gaps1 n).isSalient_cone (S.T n v) (flC n z) := by
  rw [fourierLaplaceExtMultiDim_eq_ext]
  rfl

theorem F_holo (n : ℕ) (v : Fin n → Vec ι) : DifferentiableOn ℂ (S.F n v) (tube n) := by
  have h : S.F n v = fun z => _ := funext (S.F_eq n v)
  rw [h]
  exact (fourierLaplaceExtMultiDim_holomorphic _ _ _ _ _ _ (S.supported n v)).comp
    (flC n).differentiableOn fun z hz => hz

theorem F_boundary {n : ℕ} (v : Fin n → Vec ι) {η : Fin n → Pt} (hη : fl n η ∈ (gaps1 n).cone)
    (f : NTest n) : Tendsto (fun ε : ℝ => ∫ x, S.F n v (cplx x (ε • η)) * f x) (𝓝[>] 0)
      (𝓝 (S.W n v f)) := by
  have h1 := fourierLaplaceExtMultiDim_boundaryValue _ (gaps1 n).isOpen_cone
    (gaps1 n).convex_cone (gaps1 n).isCone_cone (gaps1 n).isSalient_cone
      (gaps1 n).nonempty_cone _ (S.supported n v) (fl n η) hη
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl n).symm f)
  have h2 : physicsFourierFlatCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl n).symm f) =
    four n f := rfl
  rw [h2, T_four] at h1
  refine h1.congr fun ε => ?_
  rw [integral_flatten_change_of_variables n (3 + 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [F_eq]
  have h3 : flC n (cplx x (ε • η)) =
      fun i => (fl n x i : ℂ) + (ε : ℂ) * (fl n η i : ℂ) * Complex.I := by
    funext k
    obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
    change flC n _ (ix i μ) = (fl n x (ix i μ) : ℂ) + (ε : ℂ) * (fl n η (ix i μ) : ℂ) * Complex.I
    rw [flC_ix, fl_ix, fl_ix]
    simp [cplx]
  have h4 : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl n).symm f (fl n x) = f x := by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    exact congrArg f ((fl n).symm_apply_apply x)
  rw [h3]
  exact congrArg (_ * ·) h4

theorem F_lorentz {n : ℕ} (A : SL2C) (hA : ∀ p ∈ forwardLightCone,
      (fun ν => ∑ μ, mat A μ ν * p μ) ∈ forwardLightCone)
    (v : Fin n → Vec ι) {z : Fin n → CPt} (hz : z ∈ tube n) (hz' : move (mat A) z ∈ tube n) :
    S.F n v z = S.F n (fun i => S.ρ A (v i)) (move (mat A) z) := by
  have h1 : S.F n v z = S.W n v (fourInv n (psi (gaps1 n) (flC n z))) := rfl
  rw [h1, S.W_cov n (lz A), ← T_four, F]
  refine S.T_congr _ fun p hp => ?_
  have hp' : pull (mat A) p ∈ (gaps1 n).region := fun k => by
    refine (congrArg (· ∈ forwardLightCone) (funext fun ν => ?_)).mp (hA _ (hp k))
    show ∑ μ, mat A μ ν * dirMom (tailWeight k) p μ = dirMom (tailWeight k) (pull (mat A) p) ν
    simp only [dirMom_apply, pull, fl_ix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [four_act, four_fourInv, psi_apply _ hz hp', psi_apply _ hz' hp]
  congr 2
  rw [sum_ix, sum_ix]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flC_ix, pull, fl_ix, move]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring

theorem F_translate {n : ℕ} (a : Pt) (v : Fin n → Vec ι) {z : Fin n → CPt} (hz : z ∈ tube n) :
    S.F n v z = S.F n v fun i μ => z i μ + a μ := by
  have hz' : (fun i μ => z i μ + (a μ : ℂ)) ∈ tube n := by
    rw [mem_tube] at hz ⊢
    simpa using hz
  have h1 : S.F n v z = S.W n v (fourInv n (psi (gaps1 n) (flC n z))) := rfl
  have h2 : ∀ f : NTest n, act (GNS.shift a) n f = shiftBy (fun _ => a) f := fun f =>
    SchwartzMap.ext fun x => by
      rw [act_apply, shiftBy_apply]
      refine congrArg f (funext fun i => ?_)
      show lorentzAction (sl2c_to_lorentz 1)⁻¹ (x i - a) = x i - a
      rw [map_one, inv_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have h3 : S.ρ (GNS.shift a).2 = 1 := map_one S.ρ
  rw [h1, S.W_cov n (GNS.shift a), h2, ← T_four, F, h3]
  refine S.T_congr _ fun p hp => ?_
  rw [four_shift, four_fourInv, psi_apply _ hz hp, psi_apply _ hz' hp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [← mul_add]
  refine congrArg _ ?_
  rw [sum_ix, sum_ix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [flC_ix, flC_ix]
  ring

theorem F_expand [DecidableEq ι] (n : ℕ) (v : Fin n → Vec ι) (z : Fin n → CPt) :
    S.F n v z = ∑ α : Fin n → ι, (∏ i, v i (α i)) * S.F n (fun i => Pi.single (α i) 1) z :=
  S.W_expand n v _

end Sys

end PhysProof.PCT

end

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap OSSchwartz
open GNS hiding Pt

theorem const_of_real {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (h0 : (0 : ℂ) ∈ O)
    {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h O) {c : ℂ} (hr : ∀ t : ℝ, (t : ℂ) ∈ O → h t = c) :
    ∀ s ∈ O, h s = c := by
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at h0
    exact h0
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun n =>
      Complex.ofReal_ne_zero.mpr Nat.one_div_pos_of_nat.ne'⟩
  refine (hd.analyticOnNhd hO).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := c)) hc h0 ?_
  refine hseq.frequently (Eventually.frequently ?_)
  filter_upwards [h1.eventually (hO.mem_nhds h0)] with n hn
  exact hr _ hn

theorem tube_iff {k : ℕ} {z : Fin (k + 1) → CPt} : z ∈ tube (k + 1) ↔
    (fun μ => (z 0 μ).im) ∈ openCone ∧
      ∀ j : Fin k, (fun μ => (z j.succ μ).im - (z j.castSucc μ).im) ∈ openCone := by
  rw [mem_tube]
  refine (Fin.forall_fin_succ (P := fun i => gapL i _ ∈ openCone)).trans (and_congr ?_ ?_)
  · refine iff_of_eq (congrArg (· ∈ openCone) (funext fun μ => ?_))
    rw [gapL_apply, fl_ix, dite_eq_right (by simp), sub_zero]
  · refine forall_congr' fun j => iff_of_eq (congrArg (· ∈ openCone) (funext fun μ => ?_))
    rw [gapL_apply, fl_ix, dite_eq_left (by simp), fl_ix]
    rfl

theorem ordered_iff {k : ℕ} {z : Fin (k + 1) → CPt} : z ∈ orderedTube (k + 1) ↔
    ∀ j : Fin k, (fun μ => (z j.succ μ).im - (z j.castSucc μ).im) ∈ openCone := by
  rw [Bridge.mem_orderedTube_iff]
  exact ⟨fun h j => h _ _ j.castSucc_lt_succ, fun h => Bridge.sub_mem_openCone h⟩

theorem tube_ordered {k : ℕ} {z : Fin (k + 1) → CPt} (hz : z ∈ tube (k + 1)) :
    z ∈ orderedTube (k + 1) := ordered_iff.mpr (tube_iff.mp hz).2

def ie : CPt := fun μ => (timeVec μ : ℂ) * Complex.I

def anchor {k : ℕ} (z : Fin (k + 1) → CPt) : Fin (k + 1) → CPt := fun i μ => z i μ - z 0 μ + ie μ

theorem anchor_mem {k : ℕ} {z : Fin (k + 1) → CPt} (hz : z ∈ orderedTube (k + 1)) :
    anchor z ∈ tube (k + 1) := by
  refine tube_iff.mpr ⟨?_, fun j => ?_⟩
  · convert timeVec_mem using 2 with μ
    simp [anchor, ie]
  · convert ordered_iff.mp hz j using 2 with μ
    simp [anchor]

theorem anchor_add {k : ℕ} (z : Fin (k + 1) → CPt) (c : CPt) :
    anchor (fun i μ => z i μ + c μ) = anchor z := by
  funext i μ
  simp only [anchor]
  ring

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace Sys

variable (S : Sys ι H)

theorem F_shift {n : ℕ} (v : Fin n → Vec ι) (ζ : CPt) {z : Fin n → CPt} (hz : z ∈ tube n)
    (hz' : (fun i μ => z i μ + ζ μ) ∈ tube n) : S.F n v (fun i μ => z i μ + ζ μ) = S.F n v z := by
  let m : ℂ → Fin n → CPt := fun s i μ => z i μ + s * ((ζ μ).im : ℂ)
  have hm : Differentiable ℂ m := by
    refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
    exact (differentiable_id.mul_const _).const_add _
  have him : ∀ s, m s ∈ tube n ↔ (fun i μ => (z i μ).im + s.im * (ζ μ).im) ∈ fl n ⁻¹' (gaps1 n).cone :=
    fun s => by
      rw [mem_tube]
      refine iff_of_eq (congrArg (fun y => fl n y ∈ (gaps1 n).cone) ?_)
      funext i μ
      simp [m]
  have hO : IsOpen (m ⁻¹' tube n) := (isOpen_tube n).preimage hm.continuous
  have hcv : Convex ℝ (m ⁻¹' tube n) := by
    intro s hs t ht a b ha hb hab
    refine (congrArg (· ∈ tube n) (funext fun i => funext fun μ => ?_)).mp
      (convex_tube n hs ht ha hb hab)
    show (a : ℝ) • (z i μ + s * _) + (b : ℝ) • (z i μ + t * _) = z i μ + (a • s + b • t) * _
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    linear_combination z i μ * this
  have h0 : m 0 = z := by funext i μ; simp [m]
  have h1 : m Complex.I ∈ tube n := by
    refine (him _).mpr ?_
    convert mem_tube.mp hz' using 4
    simp
  have key := const_of_real hO hcv.isPreconnected (show m 0 ∈ tube n from h0 ▸ hz)
    (h := fun s => S.F n v (m s)) (c := S.F n v z)
    ((S.F_holo n v).comp hm.differentiableOn fun s hs => hs) (fun t _ => by
      rw [S.F_translate (fun μ => t * (ζ μ).im) v hz]
      refine congrArg _ (funext fun i => funext fun μ => ?_)
      simp [m]) Complex.I h1
  rw [← key, S.F_translate (fun μ => (ζ μ).re) v h1]
  refine congrArg _ (funext fun i => funext fun μ => ?_)
  show _ = z i μ + Complex.I * _ + _
  conv_lhs => rw [← Complex.re_add_im (ζ μ)]
  ring

def G (k : ℕ) (v : Fin (k + 1) → Vec ι) (z : Fin (k + 1) → CPt) : ℂ := S.F (k + 1) v (anchor z)

variable {k : ℕ}

theorem G_add (v : Fin (k + 1) → Vec ι) (z : Fin (k + 1) → CPt) (c : CPt) :
    S.G k v (fun i μ => z i μ + c μ) = S.G k v z := by rw [G, anchor_add, G]

theorem G_eq (v : Fin (k + 1) → Vec ι) {z : Fin (k + 1) → CPt} (hz : z ∈ tube (k + 1)) :
    S.G k v z = S.F (k + 1) v z := by
  have h : anchor z = fun i μ => z i μ + (ie μ - z 0 μ) := by
    funext i μ
    simp only [anchor]
    ring
  rw [G, h]
  exact S.F_shift v _ hz (h ▸ anchor_mem (tube_ordered hz))

theorem G_holo (v : Fin (k + 1) → Vec ι) : DifferentiableOn ℂ (S.G k v) (orderedTube (k + 1)) := by
  refine (S.F_holo (k + 1) v).comp (Differentiable.differentiableOn ?_) fun z hz => anchor_mem hz
  unfold anchor
  fun_prop

theorem G_expand [DecidableEq ι] (v : Fin (k + 1) → Vec ι) (z : Fin (k + 1) → CPt) :
    S.G k v z = ∑ α : Fin (k + 1) → ι, (∏ i, v i (α i)) * S.G k (fun i => Pi.single (α i) 1) z :=
  S.F_expand _ v _

def ConePreserving (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ p ∈ openCone, (fun μ => ∑ ν, M μ ν * p ν) ∈ openCone) ∧
    ∀ p ∈ forwardLightCone, (fun ν => ∑ μ, M μ ν * p μ) ∈ forwardLightCone

theorem move_im (M : Matrix (Fin 4) (Fin 4) ℝ) {n : ℕ} (z : Fin n → CPt) (i : Fin n) (μ : Fin 4) :
    (move M z i μ).im = ∑ ν, M μ ν * (z i ν).im := by
  rw [move, Complex.im_sum]
  exact Finset.sum_congr rfl fun ν _ => Complex.im_ofReal_mul _ _

theorem move_tube {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : ConePreserving M) {z : Fin (k + 1) → CPt}
    (hz : z ∈ tube (k + 1)) : move M z ∈ tube (k + 1) := by
  obtain ⟨h1, h2⟩ := tube_iff.mp hz
  refine tube_iff.mpr ⟨?_, fun j => ?_⟩
  · simp only [move_im]
    exact hM.1 _ h1
  · simp only [move_im, ← Finset.sum_sub_distrib, ← mul_sub]
    exact hM.1 _ (h2 j)

theorem G_lorentz (A : SL2C) (hA : ConePreserving (mat A)) (v : Fin (k + 1) → Vec ι)
    {z : Fin (k + 1) → CPt} (hz : z ∈ orderedTube (k + 1)) :
    S.G k v z = S.G k (fun i => S.ρ A (v i)) (move (mat A) z) := by
  have h1 := anchor_mem hz
  have h2 := move_tube hA h1
  rw [G, S.F_lorentz A hA.2 v h1 h2, ← S.G_eq _ h2]
  have h3 : move (mat A) (anchor z) = fun i μ => move (mat A) z i μ +
      ∑ ν, (mat A μ ν : ℂ) * (ie ν - z 0 ν) := by
    funext i μ
    simp only [move, anchor, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [h3, G_add]

def ladder (n : ℕ) : Fin n → Pt := fun i => ((i : ℕ) + 1 : ℝ) • timeVec

theorem ladder_tube (x : Fin (k + 1) → Pt) {ε : ℝ} (hε : 0 < ε) :
    cplx x (ε • ladder (k + 1)) ∈ tube (k + 1) := by
  refine tube_iff.mpr ⟨?_, fun j => ?_⟩
  · convert smul_mem_openCone timeVec_mem hε using 2 with μ
    simp [cplx, ladder]
  · convert smul_mem_openCone timeVec_mem hε using 2 with μ
    simp [cplx, ladder]
    ring

theorem G_boundary (v : Fin (k + 1) → Vec ι) (f : NTest (k + 1)) :
    Tendsto (fun ε : ℝ => ∫ x, S.G k v (cplx x (ε • ladder (k + 1))) * f x) (𝓝[>] 0)
      (𝓝 (S.W (k + 1) v f)) := by
  have h : fl (k + 1) (ladder (k + 1)) ∈ (gaps1 (k + 1)).cone := by
    have h1 := mem_tube.mp (ladder_tube (k := k) 0 one_pos)
    simpa [cplx] using h1
  refine (S.F_boundary v h f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [S.G_eq v (ladder_tube x hε)]

end Sys

end PhysProof.PCT
