import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Hermitian Cyclic Wightman Fields — The adjoint, temperedness, cyclicity and complex-boost data under which the PCT theorem is stated. -/

noncomputable section
open Filter
open scoped Topology

namespace PhysProof

def totalReflect : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 4))).toContinuousLinearEquiv

theorem totalReflect_apply (f : SchwartzSpace4) (x : EuclideanSpace ℝ (Fin 4)) :
    totalReflect f x = f (-x) := by
  simp [totalReflect]

theorem totalReflect_totalReflect (f : SchwartzSpace4) :
    totalReflect (totalReflect f) = f := by
  ext x
  rw [totalReflect_apply, totalReflect_apply, neg_neg]

def zBoost (t : ℝ) : SL2C :=
  ⟨!![((Real.exp (t / 2) : ℝ) : ℂ), 0; 0, ((Real.exp (-(t / 2)) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two_of, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    simp⟩

def zRotation (θ : ℝ) : SL2C :=
  ⟨!![Complex.exp (-((θ : ℂ) / 2 * Complex.I)), 0; 0, Complex.exp ((θ : ℂ) / 2 * Complex.I)], by
    rw [Matrix.det_fin_two_of, ← Complex.exp_add]
    simp⟩

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace WightmanTheory

def vacuumVector (qft : WightmanTheory FI H) : qft.commonDomain :=
  ⟨qft.vacuum, qft.vacuum_in_domain⟩

def fieldWord (qft : WightmanTheory FI H) (ops : List (FI × SchwartzSpace4)) :
    qft.commonDomain :=
  qft.applyFieldOps ops qft.vacuumVector

def vacuumDomain (qft : WightmanTheory FI H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H))

theorem fieldWord_nil (qft : WightmanTheory FI H) : qft.fieldWord [] = qft.vacuumVector :=
  qft.applyFieldOps_nil _

theorem fieldWord_cons (qft : WightmanTheory FI H) (α : FI) (f : SchwartzSpace4)
    (ops : List (FI × SchwartzSpace4)) :
    qft.fieldWord ((α, f) :: ops) = qft.fieldMap α f (qft.fieldWord ops) :=
  qft.applyFieldOps_cons α f ops _

theorem fieldWord_mem_vacuumDomain (qft : WightmanTheory FI H)
    (ops : List (FI × SchwartzSpace4)) : (qft.fieldWord ops : H) ∈ qft.vacuumDomain :=
  Submodule.subset_span ⟨ops, rfl⟩

theorem vacuum_mem_vacuumDomain (qft : WightmanTheory FI H) :
    qft.vacuum ∈ qft.vacuumDomain :=
  qft.fieldWord_mem_vacuumDomain []

theorem vacuumDomain_le_commonDomain (qft : WightmanTheory FI H) :
    qft.vacuumDomain ≤ qft.commonDomain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ops, rfl⟩
  exact (qft.fieldWord ops).2

theorem vacuumDomain_eq_map (qft : WightmanTheory FI H) :
    qft.vacuumDomain =
      (Submodule.span ℂ (Set.range qft.fieldWord)).map qft.commonDomain.subtype := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem mem_vacuumDomain_iff (qft : WightmanTheory FI H) (x : qft.commonDomain) :
    (x : H) ∈ qft.vacuumDomain ↔ x ∈ Submodule.span ℂ (Set.range qft.fieldWord) := by
  rw [vacuumDomain_eq_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h : y = x := Subtype.ext hxy
    exact h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem fieldMap_mem_vacuumDomain (qft : WightmanTheory FI H) (α : FI) (f : SchwartzSpace4)
    (x : qft.commonDomain) (hx : (x : H) ∈ qft.vacuumDomain) :
    (qft.fieldMap α f x : H) ∈ qft.vacuumDomain := by
  have h : Submodule.span ℂ (Set.range qft.fieldWord) ≤
      (Submodule.span ℂ (Set.range qft.fieldWord)).comap (qft.fieldMap α f) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ops, rfl⟩
    show qft.fieldMap α f (qft.fieldWord ops) ∈ Submodule.span ℂ (Set.range qft.fieldWord)
    exact Submodule.subset_span ⟨(α, f) :: ops, qft.fieldWord_cons α f ops⟩
  exact (qft.mem_vacuumDomain_iff _).mpr (h ((qft.mem_vacuumDomain_iff x).mp hx))

theorem poincareRep_mem_vacuumDomain (qft : WightmanTheory FI H) (g : PoincareCover) {v : H}
    (hv : v ∈ qft.vacuumDomain) : qft.poincareRep g v ∈ qft.vacuumDomain := by
  have hword : ∀ ops, qft.poincareRep g (qft.fieldWord ops : H) ∈ qft.vacuumDomain := by
    intro ops
    induction ops with
    | nil =>
      have h : qft.poincareRep g (qft.fieldWord [] : H) = qft.vacuum := qft.vacuum_invariant g
      rw [h]
      exact qft.vacuum_mem_vacuumDomain
    | cons p ops ih =>
      obtain ⟨α, f⟩ := p
      rw [qft.fieldWord_cons, qft.covariance g α f (qft.fieldWord ops)]
      exact Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (qft.fieldMap_mem_vacuumDomain β _ _ ih)
  have hle : qft.vacuumDomain ≤
      qft.vacuumDomain.comap (qft.poincareRep g).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ops, rfl⟩
    exact hword ops
  exact hle hv

theorem vacuumDomain_le (qft : WightmanTheory FI H) (K : Submodule ℂ H) (hΩ : qft.vacuum ∈ K)
    (hK : ∀ (α : FI) (f : SchwartzSpace4) (x : qft.commonDomain),
      (x : H) ∈ K → (qft.fieldMap α f x : H) ∈ K) : qft.vacuumDomain ≤ K := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ops, rfl⟩
  show (qft.fieldWord ops : H) ∈ K
  induction ops with
  | nil => exact hΩ
  | cons p ops ih =>
    obtain ⟨α, f⟩ := p
    rw [qft.fieldWord_cons]
    exact hK α f _ ih

end WightmanTheory

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure HermitianCyclicFields (qft : WightmanTheory FI H) where
  starIndex : FI → FI
  starIndex_involutive : Function.Involutive starIndex
  hermitian : ∀ (α : FI) (f : SchwartzSpace4) (ψ χ : qft.commonDomain),
    @inner ℂ H _ (qft.fieldMap α f ψ : H) (χ : H) =
      @inner ℂ H _ (ψ : H) (qft.fieldMap (starIndex α) f χ : H)
  tempered : ∀ (α : FI) (ψ χ : qft.commonDomain),
    ∃ T : SchwartzSpace4 →L[ℝ] ℂ, ∀ f, T f = @inner ℂ H _ (ψ : H) (qft.fieldMap α f χ : H)
  cyclic : Dense (qft.vacuumDomain : Set H)
  complexBoost : ℂ → Matrix FI FI ℂ
  complexBoost_differentiable : ∀ α β, Differentiable ℂ fun z => complexBoost z α β
  complexBoost_ofReal : ∀ t : ℝ, complexBoost t = Matrix.of (qft.spinRep (zBoost t))

namespace HermitianCyclicFields

variable {qft : WightmanTheory FI H}

def pctMatrix (hF : HermitianCyclicFields qft) : Matrix FI FI ℂ :=
  Matrix.of (qft.spinRep (zRotation Real.pi)) * hF.complexBoost (Real.pi * Complex.I)

theorem complexBoost_unique (h k : HermitianCyclicFields qft) :
    h.complexBoost = k.complexBoost := by
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h0
      exact h0
    · exact Complex.ofReal_ne_zero.mpr Nat.one_div_pos_of_nat.ne'
  funext z
  ext α β
  have hEq : (fun w => h.complexBoost w α β) = fun w => k.complexBoost w α β := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (fun w _ => (h.complexBoost_differentiable α β).analyticAt w)
      (fun w _ => (k.complexBoost_differentiable α β).analyticAt w) ?_
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    show h.complexBoost ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) α β =
      k.complexBoost ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) α β
    rw [h.complexBoost_ofReal, k.complexBoost_ofReal]
  exact congrFun hEq z

theorem pctMatrix_unique (h k : HermitianCyclicFields qft) : h.pctMatrix = k.pctMatrix := by
  unfold pctMatrix
  rw [h.complexBoost_unique k]

theorem not_nonempty_of_field_eq_zero (hzero : ∀ α f x, qft.fieldMap α f x = 0)
    (hbig : ∃ v : H, ∀ c : ℂ, v ≠ c • qft.vacuum) : ¬ Nonempty (HermitianCyclicFields qft) := by
  rintro ⟨hF⟩
  obtain ⟨v, hv⟩ := hbig
  have hle : qft.vacuumDomain ≤ Submodule.span ℂ {qft.vacuum} :=
    qft.vacuumDomain_le _ (Submodule.mem_span_singleton_self _) fun α f x _ => by
      rw [hzero]
      exact Submodule.zero_mem _
  have hclosed : IsClosed (Submodule.span ℂ {qft.vacuum} : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  have hv' : v ∈ (Submodule.span ℂ {qft.vacuum} : Set H) :=
    hclosed.closure_subset_iff.mpr (fun x hx => hle hx) (hF.cyclic v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv'
  exact hv c hc.symm

end HermitianCyclicFields

assert_pure_kernel totalReflect_apply
assert_pure_kernel totalReflect_totalReflect
assert_pure_kernel WightmanTheory.vacuumDomain_le_commonDomain
assert_pure_kernel WightmanTheory.mem_vacuumDomain_iff
assert_pure_kernel WightmanTheory.fieldMap_mem_vacuumDomain
assert_pure_kernel WightmanTheory.poincareRep_mem_vacuumDomain
assert_pure_kernel WightmanTheory.vacuumDomain_le
assert_pure_kernel HermitianCyclicFields.complexBoost_unique
assert_pure_kernel HermitianCyclicFields.pctMatrix_unique
assert_pure_kernel HermitianCyclicFields.not_nonempty_of_field_eq_zero

end PhysProof
