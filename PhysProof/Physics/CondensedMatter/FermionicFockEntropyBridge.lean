import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
import PhysProof.QuantumInfo.VonNeumann
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Fermionic Fock-Space Entropy Bridge — Equates Fock `MState` `Sᵥₙ` of a filled Fermi sea to `fermiTraceFunctional` via CAR and Peschel factorization (finite-lattice non-interacting Slater states only; no universal 1/4). -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate Kronecker
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

namespace PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge

section FermionicFockSpace

abbrev FockIdx (V : Type*) : Type _ := V → Bool

def fockSupp {V : Type*} [Fintype V] [DecidableEq V] (m : FockIdx V) : Finset V :=
  Finset.univ.filter fun x => m x = true

def fockEmpty (V : Type*) : FockIdx V :=
  fun _ => false

def jwParityCount {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (x : V) : ℕ :=
  (Finset.univ.filter fun y : V => ord y < ord x ∧ m y = true).card

def fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  Matrix.of fun m' m =>
    if m x = false ∧ m' = Function.update m x true then
      (-1 : ℂ) ^ jwParityCount ord m x
    else 0

def fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  (fermiCreate ord x)ᴴ

def fermiNumber {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  fermiCreate ord x * fermiAnnihilate ord x

theorem fockIdx_card (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FockIdx V) = 2 ^ Fintype.card V := by
  sorry

theorem fermiCreate_anticomm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiCreate ord x * fermiCreate ord y + fermiCreate ord y * fermiCreate ord x = 0 := by
  sorry

theorem fermiAnnihilate_anticomm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiAnnihilate ord x * fermiAnnihilate ord y +
      fermiAnnihilate ord y * fermiAnnihilate ord x = 0 := by
  sorry

theorem fermiCreate_sq_zero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiCreate ord x * fermiCreate ord x = 0 := by
  sorry

theorem fermiAnnihilate_sq_zero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiAnnihilate ord x * fermiAnnihilate ord x = 0 := by
  sorry

theorem fermiCAR {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiAnnihilate ord x * fermiCreate ord y + fermiCreate ord y * fermiAnnihilate ord x =
      if x = y then 1 else 0 := by
  sorry

theorem fermiNumber_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiNumber ord x =
      Matrix.diagonal fun m : FockIdx V => if m x = true then (1 : ℂ) else 0 := by
  sorry

theorem fermiAnnihilate_vacuum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiAnnihilate ord x *ᵥ (Ket.basis (fockEmpty V)).vec = 0 := by
  sorry

end FermionicFockSpace

section SecondQuantization

def occEnum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) : Fin (fockSupp m).card → V :=
  fun k =>
    ord.symm (((fockSupp m).image ord).orderEmbOfFin
      (Finset.card_image_of_injective _ ord.injective) k)

def secondQuantMat {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  Matrix.of fun m₁ m₂ =>
    if h : (fockSupp m₁).card = (fockSupp m₂).card then
      Matrix.det (Matrix.of fun i j : Fin (fockSupp m₁).card =>
        U (occEnum ord m₁ i) (occEnum ord m₂ (Fin.cast h j)))
    else 0

theorem secondQuantMat_mul {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A B : Matrix V V ℂ) :
    secondQuantMat ord (A * B) = secondQuantMat ord A * secondQuantMat ord B := by
  sorry

theorem secondQuantMat_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) :
    secondQuantMat ord Uᴴ = (secondQuantMat ord U)ᴴ := by
  sorry

theorem secondQuantMat_one {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) :
    secondQuantMat ord (1 : Matrix V V ℂ) = 1 := by
  sorry

theorem secondQuantMat_mem_unitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) (hU : U ∈ Matrix.unitaryGroup V ℂ) :
    secondQuantMat ord U ∈ Matrix.unitaryGroup (FockIdx V) ℂ := by
  sorry

def secondQuantUnitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) : 𝐔[FockIdx V] :=
  ⟨secondQuantMat ord U.val, secondQuantMat_mem_unitary ord U.val U.property⟩

theorem secondQuantMat_mul_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) (x : V) :
    secondQuantMat ord U * fermiCreate ord x =
      (∑ y : V, U y x • fermiCreate ord y) * secondQuantMat ord U := by
  sorry

theorem secondQuantUnitary_conj_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (x : V) :
    (secondQuantUnitary ord U).val * fermiCreate ord x * (secondQuantUnitary ord U).valᴴ =
      ∑ y : V, U.val y x • fermiCreate ord y := by
  sorry

theorem secondQuantUnitary_conj_fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (x : V) :
    (secondQuantUnitary ord U).val * fermiAnnihilate ord x * (secondQuantUnitary ord U).valᴴ =
      ∑ y : V, star (U.val y x) • fermiAnnihilate ord y := by
  sorry

theorem secondQuantUnitary_col_norm_sq {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (S : FockIdx V) :
    ∑ m : FockIdx V, ‖secondQuantMat ord U.val m S‖ ^ 2 = 1 := by
  sorry

def slaterKet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (S : FockIdx V) : Ket (FockIdx V) where
  vec m := secondQuantMat ord U.val m S
  normalized' := secondQuantUnitary_col_norm_sq ord U S

def occMask {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : P.IsHermitian) : FockIdx V :=
  fun k => by
    classical
    exact decide (1 / 2 < hP.eigenvalues k)

def fermiSeaKet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) : Ket (FockIdx V) :=
  slaterKet ord hP.1.eigenvectorUnitary (occMask P hP.1)

def fermiSeaState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) : MState (FockIdx V) :=
  MState.pure (fermiSeaKet ord P hP)

def secondQuantHam {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  ∑ x : V, ∑ y : V, H x y • (fermiCreate ord x * fermiAnnihilate ord y)

theorem fermiSeaState_eq_of_eigendecomp {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P)
    (U : 𝐔[V]) (S : FockIdx V)
    (hdecomp : P = U.val * Matrix.diagonal (fun k => if S k then (1 : ℂ) else 0) * U.valᴴ) :
    fermiSeaState ord P hP = MState.pure (slaterKet ord U S) := by
  sorry

theorem fermiSeaState_purity {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) :
    (fermiSeaState ord P hP).purity = 1 ∧ Sᵥₙ (fermiSeaState ord P hP) = 0 := by
  sorry

theorem fermiSeaState_twoPoint_eq_proj {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (x y : V) :
    ((fermiSeaState ord P hP).m * (fermiCreate ord y * fermiAnnihilate ord x)).trace = P x y := by
  sorry

theorem secondQuantHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) :
    (secondQuantHam ord H).IsHermitian := by
  sorry

theorem fermiSeaState_is_groundState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ) :
    let H2 := secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ))
    let P := fermiProj H μ
    let hP := fermiProj_isOrthogonalProj H hH μ
    let E0 : ℝ := ∑ k : V, if hH.eigenvalues k ≤ μ then hH.eigenvalues k - μ else 0
    H2 *ᵥ (fermiSeaKet ord P hP).vec = (E0 : ℂ) • (fermiSeaKet ord P hP).vec ∧
    ∀ ρ : MState (FockIdx V),
      (H2 * (fermiSeaState ord P hP).m).trace.re ≤ (H2 * ρ.m).trace.re := by
  sorry

theorem fermiSeaState_unique_groundState_of_gap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ)
    (hgap : ∀ k : V, 0 < |hH.eigenvalues k - μ|)
    (ρ : MState (FockIdx V))
    (hmin : (secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ)) * ρ.m).trace.re ≤
      (secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ)) *
        (fermiSeaState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ)).m).trace.re) :
    ρ = fermiSeaState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) := by
  sorry

end SecondQuantization

section PeschelBridge

def subOrder {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) : A ≃ Fin A.card :=
  let iso : Fin A.card ≃o (A.image ord : Set (Fin n)) :=
    (A.image ord).orderIsoOfFin (Finset.card_image_of_injective A ord.injective)
  let e1 : A ≃ (A.image ord : Set (Fin n)) :=
    { toFun := fun a => ⟨ord a.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem ord a.property)⟩
      invFun := fun y => ⟨ord.symm y.val, by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp y.property) with ⟨x, hxA, hxy⟩
        rwa [← hxy, ord.symm_apply_apply]⟩
      left_inv := fun a => Subtype.ext (ord.symm_apply_apply a.val)
      right_inv := fun y => Subtype.ext (ord.apply_symm_apply y.val) }
  e1.trans iso.toEquiv.symm

def fockSplitEquiv {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    FockIdx A × FockIdx (Aᶜ : Finset V) ≃ FockIdx V where
  toFun p x :=
    if hx : x ∈ A then p.1 ⟨x, hx⟩ else p.2 ⟨x, Finset.mem_compl.mpr hx⟩
  invFun m := (fun a => m a.val, fun b => m b.val)
  left_inv p := by
    apply Prod.ext
    · funext a
      simp [a.property]
    · funext b
      have hb : b.val ∉ A := Finset.mem_compl.mp b.property
      simp [hb]
  right_inv m := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]

def fockCrossInv {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)) : ℕ :=
  (Finset.univ.filter fun p : A × (Aᶜ : Finset V) =>
    nA p.1 = true ∧ nB p.2 = true ∧ ord p.2.val < ord p.1.val).card

def fockSplitSign {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (p : FockIdx A × FockIdx (Aᶜ : Finset V)) : ℂ :=
  (-1 : ℂ) ^ fockCrossInv ord A p.1 p.2

def fockSplitSignUnitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)] :=
  ⟨Matrix.diagonal (fockSplitSign ord A), by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, Pi.star_apply, fockSplitSign, star_pow, star_neg, star_one, ← mul_pow]
      norm_num
    · simp [hpq]⟩

def fermiBipartition {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V)) :
    MState (FockIdx A × FockIdx (Aᶜ : Finset V)) :=
  (ρ.relabel (fockSplitEquiv A)).U_conj (fockSplitSignUnitary ord A)

def fermiReducedState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V)) :
    MState (FockIdx A) :=
  (fermiBipartition ord A ρ).traceRight

def fermiSeaReducedState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    MState (FockIdx A) :=
  fermiReducedState ord A (fermiSeaState ord P hP)

def fermiSubEmbed {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (O : Matrix (FockIdx A) (FockIdx A) ℂ) :
    Matrix (FockIdx V) (FockIdx V) ℂ :=
  ((fockSplitSignUnitary ord A).valᴴ *
      (O ⊗ₖ (1 : Matrix (FockIdx (Aᶜ : Finset V)) (FockIdx (Aᶜ : Finset V)) ℂ)) *
      (fockSplitSignUnitary ord A).val).submatrix
    (fockSplitEquiv A).symm (fockSplitEquiv A).symm

def productBernoulliProb {α : Type*} [Fintype α] [DecidableEq α]
    (lam : α → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1) :
    ProbDistribution (FockIdx α) :=
  ProbDistribution.mk'
    (fun m => ∏ i : α, if m i = true then lam i else 1 - lam i)
    (fun m => Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact h0 i
      · exact sub_nonneg.mpr (h1 i))
    (by
      rw [← Fintype.prod_sum (fun (i : α) (b : Bool) => if b = true then lam i else 1 - lam i)]
      refine Finset.prod_eq_one fun i _ => ?_
      simp)

theorem fermiSubEmbed_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a : A) :
    fermiSubEmbed ord A (fermiCreate (subOrder ord A) a) = fermiCreate ord a.val := by
  sorry

theorem fermiSubEmbed_fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a : A) :
    fermiSubEmbed ord A (fermiAnnihilate (subOrder ord A) a) = fermiAnnihilate ord a.val := by
  sorry

theorem fermiReducedState_expectation {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V))
    (O : Matrix (FockIdx A) (FockIdx A) ℂ) :
    ((fermiReducedState ord A ρ).m * O).trace = (ρ.m * fermiSubEmbed ord A O).trace := by
  sorry

theorem fermiSeaReducedState_twoPoint_eq_principalBlock {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P)
    (A : Finset V) (x y : A) :
    ((fermiSeaReducedState ord P hP A).m *
      (fermiCreate (subOrder ord A) y * fermiAnnihilate (subOrder ord A) x)).trace =
      principalBlock P A x y := by
  sorry

theorem fermiSeaReducedState_peschel_factorization {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    let hPA := principalBlock_isHermitian hP.1 A
    fermiSeaReducedState ord P hP A =
      (MState.ofClassical (productBernoulliProb hPA.eigenvalues
        (fun i => (principalBlock_eigenvalues_mem_Icc P hP A i).1)
        (fun i => (principalBlock_eigenvalues_mem_Icc P hP A i).2))).U_conj
        (secondQuantUnitary (subOrder ord A) hPA.eigenvectorUnitary) := by
  sorry

theorem Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord P hP A) = fermiTraceFunctional P A := by
  sorry

theorem Sᵥₙ_fermiSeaReducedState_order_independent {V : Type*} [Fintype V] [DecidableEq V]
    {n₁ n₂ : ℕ} (ord₁ : V ≃ Fin n₁) (ord₂ : V ≃ Fin n₂)
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord₁ P hP A) = Sᵥₙ (fermiSeaReducedState ord₂ P hP A) := by
  sorry

theorem Sᵥₙ_fermiSeaReducedState_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord P hP (Aᶜ : Finset V)) =
      Sᵥₙ (fermiSeaReducedState ord P hP A) := by
  sorry

end PeschelBridge

section AreaLawUpgrades

theorem gapped_free_fermion_box_area_law_vonNeumann
    {d n : ℕ} (L : Fin d → ℕ) (ord : Box L ≃ Fin n)
    (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0)
    (hhop : ∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (A : Finset (Box L)) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) A) ≤
      boxAreaLawConst d R M_hop g * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  sorry

theorem gapped_free_fermion_box_area_law_uniform_vonNeumann
    (d : ℕ) (g R M_hop : ℝ) (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin d → ℕ) (n : ℕ) (ord : Box L ≃ Fin n)
        (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian) (μ : ℝ),
        (∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|) →
        (∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0) →
        (∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) →
        ∀ A : Finset (Box L),
          Sᵥₙ (fermiSeaReducedState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) A) ≤
            C * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  sorry

theorem sshModel_uniform_area_law_vonNeumann
    (t1 t2 : ℝ) (ht : |t2| < |t1|) (N : ℕ)
    {n : ℕ} (ord : Fin (2 * N) ≃ Fin n) (A : Finset (Fin (2 * N))) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (PhysProof.sshModel N t1 t2).toMatrix 0)
      (fermiProj_isOrthogonalProj _ (PhysProof.sshModel N t1 t2).matrix_isHermitian 0) A) ≤
      boxAreaLawConst 1 1 (|t1| + |t2|) (2 * (|t1| - |t2|)) *
        ((innerBoundary (chainAdj (2 * N)) A).card : ℝ) := by
  sorry

theorem staggeredGridHam_uniform_area_law_vonNeumann
    (m t : ℝ) (ht : t ≠ 0) (hmt : 4 * |t| < m)
    (L₁ L₂ : ℕ) {n : ℕ} (ord : Box ![L₁, L₂] ≃ Fin n) (A : Finset (Box ![L₁, L₂])) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (staggeredGridHam L₁ L₂ m t) 0)
      (fermiProj_isOrthogonalProj _ (staggeredGridHam_isHermitian L₁ L₂ m t) 0) A) ≤
      boxAreaLawConst 2 1 (4 * |t|) (2 * (m - 4 * |t|)) *
        ((innerBoundary (boxAdj ![L₁, L₂]) A).card : ℝ) := by
  sorry

theorem gapless_ring_log_lower_bound_vonNeumann
    (L : ℕ) (hL : 1 ≤ L) {n : ℕ} (ord : Fin (4 * L + 2) ≃ Fin n) :
    (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessRingHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0) (ringInterval L)) := by
  sorry

theorem gapless_ring_no_uniform_area_law_vonNeumann :
    ¬ ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L →
      Sᵥₙ (fermiSeaReducedState (Equiv.refl (Fin (4 * L + 2)))
        (fermiProj (gaplessRingHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0) (ringInterval L)) ≤
        C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) := by
  sorry

end AreaLawUpgrades

section ConcreteWitnesses

def site0Proj2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0

theorem twoSite_dimer_singlet_witness :
    ∃ hP : IsOrthogonalProj halfProj2,
      let ord := Equiv.refl (Fin 2)
      let A : Finset (Fin 2) := {0}
      let a0 : A := ⟨0, Finset.mem_singleton_self 0⟩
      let ρA := fermiSeaReducedState ord halfProj2 hP A
      Sᵥₙ (fermiSeaState ord halfProj2 hP) = 0 ∧
      Sᵥₙ ρA = Real.log 2 ∧
      0 < Sᵥₙ ρA ∧
      (ρA.m * (fermiCreate (subOrder ord A) a0 * fermiAnnihilate (subOrder ord A) a0)).trace =
        (1 / 2 : ℂ) := by
  sorry

theorem twoSite_product_state_witness :
    ∃ hP : IsOrthogonalProj site0Proj2,
      let ord := Equiv.refl (Fin 2)
      let A : Finset (Fin 2) := {0}
      let a0 : A := ⟨0, Finset.mem_singleton_self 0⟩
      let ρA := fermiSeaReducedState ord site0Proj2 hP A
      Sᵥₙ ρA = 0 ∧
      (ρA.m * (fermiCreate (subOrder ord A) a0 * fermiAnnihilate (subOrder ord A) a0)).trace =
        (1 : ℂ) := by
  sorry

theorem sshModel_two_one_vonNeumann_witness :
    let H := (PhysProof.sshModel 2 2 1).toMatrix
    let hH := (PhysProof.sshModel 2 2 1).matrix_isHermitian
    let A : Finset (Fin (2 * 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let ρA := fermiSeaReducedState (Equiv.refl (Fin (2 * 2)))
      (fermiProj H 0) (fermiProj_isOrthogonalProj H hH 0) A
    (∀ i : Fin (2 * 2), 1 ≤ |hH.eigenvalues i|) ∧
    (innerBoundary (chainAdj (2 * 2)) A).card = 1 ∧
    0 < Sᵥₙ ρA ∧
    Sᵥₙ ρA ≤ boxAreaLawConst 1 1 3 2 * 1 := by
  sorry

theorem staggeredGridHam_2x2_vonNeumann_witness :
    let H := staggeredGridHam 2 2 5 1
    let hH := staggeredGridHam_isHermitian 2 2 5 1
    let A : Finset (Box ![2, 2]) := {origin2x2}
    Nonempty (Box ![2, 2] ≃ Fin 4) ∧
    ∀ {n : ℕ} (ord : Box ![2, 2] ≃ Fin n),
      let ρA := fermiSeaReducedState ord (fermiProj H 0) (fermiProj_isOrthogonalProj H hH 0) A
      (∀ i : Box ![2, 2], 1 ≤ |hH.eigenvalues i|) ∧
      (innerBoundary (boxAdj ![2, 2]) A).card = 1 ∧
      0 < Sᵥₙ ρA ∧
      Sᵥₙ ρA ≤ boxAreaLawConst 2 1 4 2 * 1 := by
  sorry

end ConcreteWitnesses

assert_pure_kernel FockIdx
assert_pure_kernel fockSupp
assert_pure_kernel fockEmpty
assert_pure_kernel jwParityCount
assert_pure_kernel fermiCreate
assert_pure_kernel fermiAnnihilate
assert_pure_kernel fermiNumber
assert_pure_kernel occEnum
assert_pure_kernel secondQuantMat
assert_pure_kernel occMask
assert_pure_kernel secondQuantHam
assert_pure_kernel subOrder
assert_pure_kernel fockSplitEquiv
assert_pure_kernel fockCrossInv
assert_pure_kernel fockSplitSign
assert_pure_kernel fockSplitSignUnitary
assert_pure_kernel fermiBipartition
assert_pure_kernel fermiReducedState
assert_pure_kernel fermiSubEmbed
assert_pure_kernel productBernoulliProb
assert_pure_kernel site0Proj2

end PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge
