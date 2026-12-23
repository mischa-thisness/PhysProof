import PhysProof.Physics.QFT.FreeField.PCTStatementControls
import PhysProof.Physics.QFT.FreeField.FreeScalarLocalRealKleinGordon
import PhysProof.Physics.QFT.FreeField.PauliJordanCausalSupport
import PhysProof.Physics.QFT.FreeField.PoincareFourierAction

/-! PCT Scalar–Vector Control — The free scalar field with its gradient obeys the repaired PCT law, whose spin matrix is minus one on vectors, and fails the law without that sign. -/

noncomputable section
open Filter
open scoped Topology

namespace PhysProof.PCTScalarVectorControl
open BoseFockSpace PCTStatementControls
open PauliJordan (coordinateDeriv)
open PoincareFourierAction (lorentzEuclidean)

abbrev Index := Option (Fin 4)

section spin

def blockEntry (M : Matrix (Fin 4) (Fin 4) ℂ) : Index → Index → ℂ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some μ, some ν => M ν μ

theorem blockEntry_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.of (blockEntry M) * Matrix.of (blockEntry N) = Matrix.of (blockEntry (N * M)) := by
  ext α β
  rw [Matrix.mul_apply, Fintype.sum_option]
  rcases α with _ | μ <;> rcases β with _ | ν <;>
    simp [blockEntry, Matrix.mul_apply, mul_comm]

theorem sum_blockEntry_neg_one_none {V : Type*} [AddCommGroup V] [Module ℂ V] (v : Index → V) :
    ∑ β, blockEntry (-1) none β • v β = v none := by
  rw [Fintype.sum_option]
  simp [blockEntry]

theorem sum_blockEntry_neg_one_some {V : Type*} [AddCommGroup V] [Module ℂ V] (μ : Fin 4)
    (v : Index → V) : ∑ β, blockEntry (-1) (some μ) β • v β = -v (some μ) := by
  rw [Fintype.sum_option]
  simp [blockEntry, Matrix.one_apply, ite_smul]

theorem sl2cToLorentzMatrix_of_diagonal {A : SL2C} {a d : ℂ} (hA : A.val = !![a, 0; 0, d]) :
    sl2cToLorentzMatrix A =
      !![(Complex.normSq a + Complex.normSq d) / 2, 0, 0,
          (Complex.normSq a - Complex.normSq d) / 2;
        0, (a * starRingEnd ℂ d).re, (a * starRingEnd ℂ d).im, 0;
        0, -(a * starRingEnd ℂ d).im, (a * starRingEnd ℂ d).re, 0;
        (Complex.normSq a - Complex.normSq d) / 2, 0, 0,
          (Complex.normSq a + Complex.normSq d) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cToLorentzMatrix, fromHermitian2, sl2cAct, toHermitian2, hA, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.normSq_apply, Fin.ext_iff] <;>
    ring

theorem boost_matrix (t : ℝ) : sl2cToLorentzMatrix (zBoost t) =
    !![Real.cosh t, 0, 0, Real.sinh t; 0, 1, 0, 0; 0, 0, 1, 0;
      Real.sinh t, 0, 0, Real.cosh t] := by
  have hA : (zBoost t).val =
      !![((Real.exp (t / 2) : ℝ) : ℂ), 0; 0, ((Real.exp (-(t / 2)) : ℝ) : ℂ)] := rfl
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add, ← neg_add, add_halves]
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [sl2cToLorentzMatrix_of_diagonal hA]
  simp only [Complex.normSq_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, h1, h2, h3, neg_zero, Real.cosh_eq, Real.sinh_eq]

theorem rotation_matrix : sl2cToLorentzMatrix (zRotation Real.pi) =
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
  have hA : (zRotation Real.pi).val = !![-Complex.I, 0; 0, Complex.I] := by
    have h : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
      Complex.exp_pi_div_two_mul_I
    show !![Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)), 0;
      0, Complex.exp ((Real.pi : ℂ) / 2 * Complex.I)] = _
    rw [Complex.exp_neg, h, Complex.inv_I]
  rw [sl2cToLorentzMatrix_of_diagonal hA]
  norm_num [Complex.normSq_neg, Complex.normSq_I]

def lorentzC (A : SL2C) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ν => ((sl2cToLorentzMatrix A μ ν : ℝ) : ℂ)

def boostC (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![Complex.cosh z, 0, 0, Complex.sinh z; 0, 1, 0, 0; 0, 0, 1, 0;
    Complex.sinh z, 0, 0, Complex.cosh z]

theorem boostC_ofReal (t : ℝ) : boostC t = lorentzC (zBoost t) := by
  ext i j
  show boostC t i j = ((sl2cToLorentzMatrix (zBoost t) i j : ℝ) : ℂ)
  rw [boost_matrix]
  fin_cases i <;> fin_cases j <;> simp [boostC]

theorem boostC_mul_rotation :
    boostC (Real.pi * Complex.I) * lorentzC (zRotation Real.pi) = -1 := by
  have hb : boostC (Real.pi * Complex.I) =
      !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    simp [boostC, Complex.cosh_mul_I, Complex.sinh_mul_I]
  have hr : lorentzC (zRotation Real.pi) =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
    ext i j
    show ((sl2cToLorentzMatrix (zRotation Real.pi) i j : ℝ) : ℂ) = _
    rw [rotation_matrix]
    fin_cases i <;> fin_cases j <;> simp
  rw [hb, hr]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

theorem differentiable_blockEntry_boostC (α β : Index) :
    Differentiable ℂ fun z => Matrix.of (blockEntry (boostC z)) α β := by
  rcases α with _ | μ <;> rcases β with _ | ν
  · exact differentiable_const (1 : ℂ)
  · exact differentiable_const (0 : ℂ)
  · exact differentiable_const (0 : ℂ)
  · show Differentiable ℂ fun z => boostC z ν μ
    fin_cases ν <;> fin_cases μ <;>
      simp [boostC, Complex.differentiable_cosh, Complex.differentiable_sinh]

end spin

section derivative

theorem lorentzEuclidean_single (A : SL2C) (μ : Fin 4) :
    lorentzEuclidean (sl2c_to_lorentz A) (EuclideanSpace.single μ (1 : ℝ)) =
      ∑ ν, sl2cToLorentzMatrix A ν μ • EuclideanSpace.single ν (1 : ℝ) := by
  ext i
  have h : (lorentzEuclidean (sl2c_to_lorentz A) (EuclideanSpace.single μ (1 : ℝ))) i =
      sl2cToLorentzMatrix A i μ := by
    change ((sl2cToLorentzMatrix A).mulVec (Pi.single μ (1 : ℝ))) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [h, Fin.sum_univ_four]
  fin_cases i <;> simp

theorem fderiv_act (g : PoincareCover) (f : SchwartzSpace4) (x v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (poincareActTestFn g f) x v =
      fderiv ℝ f ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm (x - WithLp.toLp 2 g.1))
        ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm v) := by
  have hfun : (poincareActTestFn g f : EuclideanSpace ℝ (Fin 4) → ℝ) =
      f ∘ fun z => (lorentzEuclidean (sl2c_to_lorentz g.2)).symm (z - WithLp.toLp 2 g.1) := by
    funext z
    rfl
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) =>
      (lorentzEuclidean (sl2c_to_lorentz g.2)).symm (z - WithLp.toLp 2 g.1))
      ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x := by
    have h := (((lorentzEuclidean (sl2c_to_lorentz g.2)).symm :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt
        (x := x - WithLp.toLp 2 g.1)).comp x
          (hasFDerivAt_sub_const (𝕜 := ℝ) (WithLp.toLp 2 g.1))
    rwa [ContinuousLinearMap.comp_id] at h
  rw [hfun, ((f.hasFDerivAt _).comp x h1).fderiv]
  rfl

theorem act_coordinateDeriv (g : PoincareCover) (μ : Fin 4) (f : SchwartzSpace4) :
    poincareActTestFn g (coordinateDeriv μ f) =
      ∑ ν, sl2cToLorentzMatrix g.2 ν μ • coordinateDeriv ν (poincareActTestFn g f) := by
  ext x
  have h := congrArg (fun v => fderiv ℝ f
    ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm (x - WithLp.toLp 2 g.1))
      ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm v)) (lorentzEuclidean_single g.2 μ)
  simp only [Fin.sum_univ_four, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
  simp only [Fin.sum_univ_four, _root_.add_apply, _root_.smul_apply,
    PauliJordan.coordinateDeriv_apply, fderiv_act]
  exact h

theorem reflect_coordinateDeriv (μ : Fin 4) (f : SchwartzSpace4) :
    totalReflect (coordinateDeriv μ f) = -coordinateDeriv μ (totalReflect f) := by
  ext x
  have hfun : (totalReflect f : EuclideanSpace ℝ (Fin 4) → ℝ) = f ∘ fun z => -z :=
    funext fun z => totalReflect_apply f z
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) => -z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x := (hasFDerivAt_id x).neg
  rw [totalReflect_apply, _root_.neg_apply, PauliJordan.coordinateDeriv_apply,
    PauliJordan.coordinateDeriv_apply, hfun, ((f.hasFDerivAt (-x)).comp x h1).fderiv]
  simp

end derivative

def testOf : Index → SchwartzSpace4 →L[ℝ] SchwartzSpace4
  | none => ContinuousLinearMap.id ℝ SchwartzSpace4
  | some μ => coordinateDeriv μ

section locality

def interval (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
    (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)

theorem interval_eq (x y : EuclideanSpace ℝ (Fin 4)) :
    interval x y = -((x 0 - y 0) * (x 0 - y 0)) + (x 1 - y 1) * (x 1 - y 1) +
      (x 2 - y 2) * (x 2 - y 2) + (x 3 - y 3) * (x 3 - y 3) :=
  lorentzInner_apply _ _

theorem continuous_interval :
    Continuous fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      interval p.1 p.2 := by
  have hi : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
  have hd : ∀ i, Continuous fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      p.1 i - p.2 i := fun i =>
    ((hi i).comp continuous_fst).sub ((hi i).comp continuous_snd)
  simp only [interval_eq]
  exact ((((hd 0).mul (hd 0)).neg.add ((hd 1).mul (hd 1))).add ((hd 2).mul (hd 2))).add
    ((hd 3).mul (hd 3))

theorem interval_nonneg_of_closure {A B : Set (EuclideanSpace ℝ (Fin 4))}
    (h : ∀ x ∈ A, ∀ y ∈ B, 0 < interval x y) {x y : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closure A) (hy : y ∈ closure B) : 0 ≤ interval x y :=
  Set.mem_Ici.mp (isClosed_Ici.closure_subset
    (map_mem_closure₂ continuous_interval hx hy fun a ha b hb => Set.mem_Ici.mpr (h a ha b hb).le))

theorem interval_pos_of_tsupport {f g f' g' : SchwartzSpace4}
    (hf : tsupport f' ⊆ tsupport f) (hg : tsupport g' ⊆ tsupport g)
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → 0 < interval x y) {x y : EuclideanSpace ℝ (Fin 4)}
    (hx : f' x ≠ 0) (hy : g' y ≠ 0) : 0 < interval x y := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
  have hcl : ∀ z, f' z ≠ 0 → 0 ≤ interval z y := fun z hz =>
    interval_nonneg_of_closure (A := Function.support f) (B := Function.support g)
      (fun a ha b hb => hsep a b ha hb) (hf (subset_tsupport _ hz)) (hg (subset_tsupport _ hy))
  have hshift : ∀ s : ℝ, ∀ᶠ ε : ℝ in 𝓝 0, f' (x + (s * ε) • e) ≠ 0 := fun s => by
    have hc : Continuous fun ε : ℝ => f' (x + (s * ε) • e) :=
      f'.continuous.comp (show Continuous fun ε : ℝ => x + (s * ε) • e by fun_prop)
    refine hc.continuousAt.eventually_ne ?_
    simpa using hx
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (f' (x + (1 * ε) • e) ≠ 0 ∧ f' (x + (-1 * ε) • e) ≠ 0) ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    (((hshift 1).and (hshift (-1))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hp, hn⟩, hε⟩ := hev.exists
  have h1 := hcl _ hp
  have h2 := hcl _ hn
  have hpos : (0 : ℝ) < ε := hε
  have hcoord : ∀ (s : ℝ) (i : Fin 4),
      (x + (s * ε) • e) i = x i + s * ε * (if i = 0 then 1 else 0) := fun s i => by
    simp [e]
  rw [interval_eq] at h1 h2 ⊢
  simp only [hcoord] at h1 h2
  simp at h1 h2
  nlinarith [mul_pos hpos hpos]

theorem testOf_tsupport (α : Index) (f : SchwartzSpace4) :
    tsupport (testOf α f) ⊆ tsupport f := by
  rcases α with _ | μ
  · exact subset_rfl
  · exact SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ (1 : ℝ)) f

end locality

variable (m : ℝ) (hm : 0 < m)

theorem fieldMap_sum_smul (c : Fin 4 → ℝ) (F : Fin 4 → SchwartzSpace4)
    (x : (freeScalarField m hm).commonDomain) :
    ((freeScalarField m hm).fieldMap () (∑ ν, c ν • F ν) x : ScalarFockSpace m hm) =
      ∑ ν, (c ν : ℂ) • ((freeScalarField m hm).fieldMap () (F ν) x : ScalarFockSpace m hm) := by
  have hx : (x : ScalarFockSpace m hm) ∈ scalarFPDomain m hm := x.2
  change segalFieldFn m hm (∑ ν, c ν • F ν) (x : ScalarFockSpace m hm) =
    ∑ ν, (c ν : ℂ) • segalFieldFn m hm (F ν) (x : ScalarFockSpace m hm)
  simp only [Fin.sum_univ_four]
  rw [segalFieldFn_add_test m hm _ _ hx, segalFieldFn_add_test m hm _ _ hx,
    segalFieldFn_add_test m hm _ _ hx, segalFieldFn_smul_test m hm _ _ hx,
    segalFieldFn_smul_test m hm _ _ hx, segalFieldFn_smul_test m hm _ _ hx,
    segalFieldFn_smul_test m hm _ _ hx]

theorem scalarVector_covariance (g : PoincareCover) (α : Index) (f : SchwartzSpace4)
    (x : (freeScalarField m hm).commonDomain) :
    (freeScalarField m hm).poincareRep g
        ((freeScalarField m hm).fieldMap () (testOf α f) x : ScalarFockSpace m hm) =
      ∑ β, blockEntry (lorentzC g.2) α β •
        ((freeScalarField m hm).fieldMap () (testOf β (poincareActTestFn g f))
          ⟨(freeScalarField m hm).poincareRep g (x : ScalarFockSpace m hm),
            (freeScalarField m hm).poincareRep_domain g x⟩ : ScalarFockSpace m hm) := by
  rw [scalar_covariance m hm g (testOf α f) x, Fintype.sum_option]
  rcases α with _ | μ
  · simp only [blockEntry, one_smul, zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  · have h : poincareActTestFn g (testOf (some μ) f) =
        ∑ ν, sl2cToLorentzMatrix g.2 ν μ • coordinateDeriv ν (poincareActTestFn g f) :=
      act_coordinateDeriv g μ f
    rw [h]
    simp only [blockEntry, zero_smul, zero_add]
    exact fieldMap_sum_smul m hm _ _ _

def scalarVectorTheory : WightmanTheory Index (ScalarFockSpace m hm) :=
  (freeScalarField m hm).replaceFields
    (fun α f => (freeScalarField m hm).fieldMap () (testOf α f))
    (fun A => blockEntry (lorentzC A))
    (scalarVector_covariance m hm)
    (fun α β f g hsep x => (freeScalarField m hm).locality () () (testOf α f) (testOf β g)
      (fun _ _ ha hb => interval_pos_of_tsupport (testOf_tsupport α f) (testOf_tsupport β g)
        hsep ha hb) x)

theorem scalarVector_cyclic :
    Dense ((scalarVectorTheory m hm).vacuumDomain : Set (ScalarFockSpace m hm)) := by
  have hle : (freeScalarField m hm).vacuumDomain ≤ (scalarVectorTheory m hm).vacuumDomain :=
    (freeScalarField m hm).vacuumDomain_le _
      (scalarVectorTheory m hm).vacuum_mem_vacuumDomain fun _ f x hx =>
        (scalarVectorTheory m hm).fieldMap_mem_vacuumDomain none f x hx
  exact (freeScalar_cyclic m hm).mono fun x hx => hle hx

def scalarVectorFields : HermitianCyclicFields (scalarVectorTheory m hm) where
  starIndex := id
  starIndex_involutive := fun _ => rfl
  hermitian := fun α f ψ χ => segalFieldFn_symmetric m hm (testOf α f) ψ.2 χ.2
  tempered := fun α ψ χ =>
    ⟨(matrixElement m hm (ψ : ScalarFockSpace m hm) χ.2).comp (testOf α), fun _ => rfl⟩
  cyclic := scalarVector_cyclic m hm
  complexBoost := fun z => Matrix.of (blockEntry (boostC z))
  complexBoost_differentiable := differentiable_blockEntry_boostC
  complexBoost_ofReal := fun t => by
    rw [boostC_ofReal]
    rfl

theorem scalarVector_pctMatrix :
    (scalarVectorFields m hm).pctMatrix = Matrix.of (blockEntry (-1)) := by
  unfold HermitianCyclicFields.pctMatrix
  show Matrix.of (blockEntry (lorentzC (zRotation Real.pi))) *
    Matrix.of (blockEntry (boostC (Real.pi * Complex.I))) = _
  rw [blockEntry_mul, boostC_mul_rotation]

theorem scalarVector_isPCTOperator :
    IsPCTOperator (scalarVectorFields m hm) (FreeScalarCPT.operator m hm) :=
  IsPCTOperator.of_commonDomain _ _ (FreeScalarCPTWightman.cpt_vacuum m hm)
    (FreeScalarCPTWightman.cpt_poincare m hm) (FreeScalarCPTWightman.cpt_domain m hm)
    fun α f x => by
      let y : (freeScalarField m hm).commonDomain :=
        ⟨(FreeScalarCPT.operator m hm).toFun (x : ScalarFockSpace m hm),
          FreeScalarCPTWightman.cpt_domain m hm x x.2⟩
      let v : Index → ScalarFockSpace m hm := fun β =>
        ((freeScalarField m hm).fieldMap () (testOf β (totalReflect f)) y :
          ScalarFockSpace m hm)
      have h : (FreeScalarCPT.operator m hm).toFun
          ((freeScalarField m hm).fieldMap () (testOf α f) x : ScalarFockSpace m hm) =
            ((freeScalarField m hm).fieldMap () (totalReflect (testOf α f)) y :
              ScalarFockSpace m hm) :=
        FreeScalarCPTWightman.cpt_field m hm (testOf α f) x
      have hT : ∀ β, (scalarVectorFields m hm).pctMatrix α β = blockEntry (-1) α β := fun β =>
        congrFun (congrFun (scalarVector_pctMatrix m hm) α) β
      show (FreeScalarCPT.operator m hm).toFun
          ((freeScalarField m hm).fieldMap () (testOf α f) x : ScalarFockSpace m hm) =
        ∑ β, (scalarVectorFields m hm).pctMatrix α β • v β
      rw [h]
      simp only [hT]
      rcases α with _ | μ
      · rw [sum_blockEntry_neg_one_none v]
        rfl
      · rw [sum_blockEntry_neg_one_some μ v]
        show segalFieldFn m hm (totalReflect (coordinateDeriv μ f)) (y : ScalarFockSpace m hm) =
          -segalFieldFn m hm (coordinateDeriv μ (totalReflect f)) (y : ScalarFockSpace m hm)
        rw [reflect_coordinateDeriv]
        exact segalFieldFn_neg_test m hm _ y.2

theorem exists_restriction_coordinateDeriv_ne_zero :
    ∃ (μ : Fin 4) (f : SchwartzSpace4), massShellRestriction m hm (coordinateDeriv μ f) ≠ 0 := by
  by_contra hcon
  have key : ∀ μ f, massShellRestriction m hm (coordinateDeriv μ f) = 0 := fun μ f => by
    by_contra h
    exact hcon ⟨μ, f, h⟩
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  have hkg := FreeScalarLocalRealKleinGordon.restriction_kleinGordon m hm f
  have hexp : PauliJordan.kleinGordon m f = coordinateDeriv 0 (coordinateDeriv 0 f) -
      (coordinateDeriv (0 : Fin 3).succ (coordinateDeriv (0 : Fin 3).succ f) +
        coordinateDeriv (1 : Fin 3).succ (coordinateDeriv (1 : Fin 3).succ f) +
        coordinateDeriv (2 : Fin 3).succ (coordinateDeriv (2 : Fin 3).succ f)) +
      (2 * Real.pi * m) ^ 2 • f := by
    simp only [PauliJordan.kleinGordon, Fin.sum_univ_three, _root_.add_apply,
      _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply]
  rw [hexp, massShellRestriction_add, massShellRestriction_sub, massShellRestriction_add,
    massShellRestriction_add, key, key, key, key, massShellRestriction_smul] at hkg
  have hzero : (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) • massShellRestriction m hm f = 0 := by
    simpa only [add_zero, sub_zero, zero_add] using hkg
  have hne : (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact hf ((smul_eq_zero.mp hzero).resolve_left hne)

theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℂ V] {w : V} (h : w = -w) :
    w = 0 :=
  (smul_eq_zero.mp ((two_smul ℂ w).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left
    two_ne_zero

theorem scalarVector_no_unsigned_reflection :
    ¬ ∃ Θ : CPTOperator (ScalarFockSpace m hm), ∀ (α : Index) (f : SchwartzSpace4),
      Θ.toFun ((scalarVectorTheory m hm).fieldMap α f (scalarVectorTheory m hm).vacuumVector :
          ScalarFockSpace m hm) =
        ((scalarVectorTheory m hm).fieldMap α (totalReflect f)
          (scalarVectorTheory m hm).vacuumVector : ScalarFockSpace m hm) := by
  rintro ⟨Θ, hΘ⟩
  obtain ⟨μ, f, hf⟩ := exists_restriction_coordinateDeriv_ne_zero m hm
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hΩ : Ω ∈ scalarFPDomain m hm := vacuum_mem_finiteParticle (OneParticleSpace m hm)
  have h1 : Θ.toFun (segalFieldFn m hm (coordinateDeriv μ (totalReflect f)) Ω) =
      segalFieldFn m hm (coordinateDeriv μ f) Ω := by
    have h := hΘ (some μ) (totalReflect f)
    rw [totalReflect_totalReflect] at h
    exact h
  have h2 : Θ.toFun (segalFieldFn m hm (coordinateDeriv μ (totalReflect f)) Ω) =
      -segalFieldFn m hm (coordinateDeriv μ f) Ω := by
    have h : Θ.toFun (segalFieldFn m hm (coordinateDeriv μ (totalReflect f)) Ω) =
        segalFieldFn m hm (totalReflect (coordinateDeriv μ (totalReflect f))) Ω :=
      hΘ none (coordinateDeriv μ (totalReflect f))
    rw [reflect_coordinateDeriv, totalReflect_totalReflect] at h
    exact h.trans (segalFieldFn_neg_test m hm _ hΩ)
  have h3 : segalFieldFn m hm (coordinateDeriv μ f) Ω = 0 :=
    eq_zero_of_eq_neg (h1.symm.trans h2)
  have h4 := segalFieldFn_vacuum_norm m hm (coordinateDeriv μ f)
  rw [show segalFieldFn m hm (coordinateDeriv μ f) (vacuum (OneParticleSpace m hm)) = 0 from h3,
    norm_zero] at h4
  exact hf (norm_eq_zero.mp h4.symm)

assert_pure_kernel blockEntry_mul
assert_pure_kernel sl2cToLorentzMatrix_of_diagonal
assert_pure_kernel boost_matrix
assert_pure_kernel rotation_matrix
assert_pure_kernel boostC_ofReal
assert_pure_kernel boostC_mul_rotation
assert_pure_kernel act_coordinateDeriv
assert_pure_kernel reflect_coordinateDeriv
assert_pure_kernel interval_pos_of_tsupport
assert_pure_kernel scalarVector_covariance
assert_pure_kernel scalarVectorTheory
assert_pure_kernel scalarVector_cyclic
assert_pure_kernel scalarVectorFields
assert_pure_kernel scalarVector_pctMatrix
assert_pure_kernel scalarVector_isPCTOperator
assert_pure_kernel exists_restriction_coordinateDeriv_ne_zero
assert_pure_kernel eq_zero_of_eq_neg
assert_pure_kernel scalarVector_no_unsigned_reflection

end PhysProof.PCTScalarVectorControl
