import PhysProof.QuantumInfo.DPI
import PhysProof.Foundations.Pregeometry.ThreeQutritBulkEntropy
import PhysProof.Foundations.Pregeometry.ThreeQutritOperatorReconstruction
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! An algebraic area operator defined by a code — Finite-dim multi-sector erasure codes on MState satisfy Harlow's entropy split with central L_A and relative-entropy equality; L_A is not geometric area until geometry is given. -/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

namespace PhysProof.OperatorAlgebraAreaOperator

abbrev CodeIdx {Sector : Type*} (BulkIn BulkOut : Sector → Type*) :=
  Σ α : Sector, BulkIn α × BulkOut α

abbrev BulkInIdx {Sector : Type*} (BulkIn : Sector → Type*) :=
  Σ α : Sector, BulkIn α

abbrev BulkOutIdx {Sector : Type*} (BulkOut : Sector → Type*) :=
  Σ α : Sector, BulkOut α

section BulkAlgebra

variable {Sector : Type*} [Fintype Sector] [DecidableEq Sector]
  {BulkIn BulkOut : Sector → Type*}
  [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
  [∀ α, Fintype (BulkOut α)] [∀ α, DecidableEq (BulkOut α)]

def embedIn (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) :
    Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ
  | ⟨α, (i, j)⟩, ⟨β, (i', j')⟩ =>
    if h : α = β then
      if j = h.symm ▸ j' then f α i (h.symm ▸ i') else 0
    else 0

def embedOut (g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ) :
    Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ
  | ⟨α, (i, j)⟩, ⟨β, (i', j')⟩ =>
    if h : α = β then
      if i = h.symm ▸ i' then g α j (h.symm ▸ j') else 0
    else 0

def embedCenter (c : Sector → ℂ) :
    Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ :=
  Matrix.diagonal (fun x : CodeIdx BulkIn BulkOut => c x.1)

def centerHerm (c : Sector → ℝ) : HermitianMat (CodeIdx BulkIn BulkOut) ℂ :=
  HermitianMat.diagonal ℂ (fun x : CodeIdx BulkIn BulkOut => c x.1)

def IsInBulkAlgebra
    (O : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) : Prop :=
  ∃ f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ, O = embedIn f

def IsInCommutant
    (O' : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) : Prop :=
  ∃ g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ, O' = embedOut g

def IsInCenter
    (Z : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) : Prop :=
  ∃ c : Sector → ℂ, Z = embedCenter c

theorem isInCommutant_iff_commutes [∀ α, Nonempty (BulkIn α)]
    (Y : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInCommutant Y ↔ ∀ X, IsInBulkAlgebra X → X * Y = Y * X := by
  sorry

theorem isInBulkAlgebra_iff_commutes [∀ α, Nonempty (BulkOut α)]
    (X : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInBulkAlgebra X ↔ ∀ Y, IsInCommutant Y → X * Y = Y * X := by
  sorry

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
theorem isInCenter_iff [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (Z : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInCenter Z ↔ IsInBulkAlgebra Z ∧ IsInCommutant Z := by
  sorry

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
theorem not_scalar_centerHerm_of_ne [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (c : Sector → ℝ) {α β : Sector} (hne : c α ≠ c β) :
    ¬ ∃ z : ℂ, (centerHerm (BulkIn := BulkIn) (BulkOut := BulkOut) c).mat =
      z • (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) := by
  sorry

end BulkAlgebra

section AlgebraicStates

variable {Sector : Type*} [Fintype Sector] [DecidableEq Sector]
  {BulkIn BulkOut : Sector → Type*}
  [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
  [∀ α, Fintype (BulkOut α)] [∀ α, DecidableEq (BulkOut α)]

private def algMatIn (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Matrix (BulkInIdx BulkIn) (BulkInIdx BulkIn) ℂ
  | ⟨α, i⟩, ⟨β, i'⟩ =>
    if h : α = β then
      ∑ j : BulkOut α, ρ.m ⟨α, (i, j)⟩ ⟨α, (h.symm ▸ i', j)⟩
    else 0

private theorem algMatIn_posSemidef (ρ : MState (CodeIdx BulkIn BulkOut)) :
    (algMatIn ρ).PosSemidef := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp ρ.psd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨α, i⟩ ⟨β, i'⟩
    simp only [Matrix.conjTranspose_apply, algMatIn]
    by_cases h : α = β
    · subst h
      simp only [↓reduceDIte, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hH := congrFun₂ ρ.Hermitian.eq ⟨α, (i, j)⟩ ⟨α, (i', j)⟩
      simpa [Matrix.conjTranspose_apply] using hH
    · have h' : β ≠ α := Ne.symm h
      simp [h, h']
  · have hquad : star x ⬝ᵥ (algMatIn ρ).mulVec x =
        ∑ p : Σ α : Sector, BulkOut α,
          star (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
            else 0) ⬝ᵥ
          ρ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
            else 0) := by
      have hlhs : star x ⬝ᵥ (algMatIn ρ).mulVec x =
          ∑ α : Sector, ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
            star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
          algMatIn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hstep : ∑ i : BulkIn α, ∑ β : Sector, ∑ i' : BulkIn β,
            star (x ⟨α, i⟩) * ((if h : α = β then
              ∑ j : BulkOut α, ρ.m ⟨α, (i, j)⟩ ⟨α, (h.symm ▸ i', j)⟩
            else 0) * x ⟨β, i'⟩) =
            ∑ i : BulkIn α, ∑ i' : BulkIn α, ∑ j : BulkOut α,
              star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single α]
          · refine Finset.sum_congr rfl fun i' _ => ?_
            simp only [↓reduceDIte, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          · intro β _ hβα
            refine Finset.sum_eq_zero fun i' _ => ?_
            simp [Ne.symm hβα]
          · intro h; exact absurd (Finset.mem_univ α) h
        rw [hstep]
        calc
          ∑ i : BulkIn α, ∑ i' : BulkIn α, ∑ j : BulkOut α,
              star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩
            = ∑ i : BulkIn α, ∑ j : BulkOut α, ∑ i' : BulkIn α,
                star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
                star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ :=
              Finset.sum_comm
      have hrhs : (∑ p : Σ α : Sector, BulkOut α,
            star (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
              else 0) ⬝ᵥ
            ρ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
              else 0)) =
          ∑ α : Sector, ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
            star (x ⟨α, i⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceDIte, ↓reduceIte]
            rw [Finset.sum_eq_single α]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_eq_single j]
              · simp [mul_assoc]
              · intro j' _ hj'j; simp [hj'j]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro β _ hβα
              refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
              simp [hβα]
            · intro h; exact absurd (Finset.mem_univ α) h
          · intro j' _ hj'j; simp [hj'j]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro β _ hβα
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j' _ => ?_
          simp [hβα]
        · intro h; exact absurd (Finset.mem_univ α) h
      exact hlhs.trans hrhs.symm
    rw [hquad]
    exact Finset.sum_nonneg fun p _ => hpsd.2 _

def algStateIn (ρ : MState (CodeIdx BulkIn BulkOut)) : MState (BulkInIdx BulkIn) where
  M := ⟨algMatIn ρ, (algMatIn_posSemidef ρ).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (algMatIn_posSemidef ρ)
  tr := by
    change (algMatIn ρ).trace.re = 1
    have htr : (algMatIn ρ).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma, Fintype.sum_prod_type, algMatIn]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [↓reduceDIte]
    rw [htr]
    exact ρ.tr

private def algMatOut (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Matrix (BulkOutIdx BulkOut) (BulkOutIdx BulkOut) ℂ
  | ⟨α, j⟩, ⟨β, j'⟩ =>
    if h : α = β then
      ∑ i : BulkIn α, ρ.m ⟨α, (i, j)⟩ ⟨α, (i, h.symm ▸ j')⟩
    else 0

private theorem algMatOut_posSemidef (ρ : MState (CodeIdx BulkIn BulkOut)) :
    (algMatOut ρ).PosSemidef := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp ρ.psd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨α, j⟩ ⟨β, j'⟩
    simp only [Matrix.conjTranspose_apply, algMatOut]
    by_cases h : α = β
    · subst h
      simp only [↓reduceDIte, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hH := congrFun₂ ρ.Hermitian.eq ⟨α, (i, j)⟩ ⟨α, (i, j')⟩
      simpa [Matrix.conjTranspose_apply] using hH
    · have h' : β ≠ α := Ne.symm h
      simp [h, h']
  · have hquad : star x ⬝ᵥ (algMatOut ρ).mulVec x =
        ∑ p : Σ α : Sector, BulkIn α,
          star (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.1 = h.symm ▸ p.2 then x ⟨c.1, c.2.2⟩ else 0
            else 0) ⬝ᵥ
          ρ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.1 = h.symm ▸ p.2 then x ⟨c.1, c.2.2⟩ else 0
            else 0) := by
      have hlhs : star x ⬝ᵥ (algMatOut ρ).mulVec x =
          ∑ α : Sector, ∑ i : BulkIn α, ∑ j : BulkOut α, ∑ j' : BulkOut α,
            star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
          algMatOut, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hstep : ∑ j : BulkOut α, ∑ β : Sector, ∑ j' : BulkOut β,
            star (x ⟨α, j⟩) * ((if h : α = β then
              ∑ i : BulkIn α, ρ.m ⟨α, (i, j)⟩ ⟨α, (i, h.symm ▸ j')⟩
            else 0) * x ⟨β, j'⟩) =
            ∑ j : BulkOut α, ∑ j' : BulkOut α, ∑ i : BulkIn α,
              star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single α]
          · refine Finset.sum_congr rfl fun j' _ => ?_
            simp only [↓reduceDIte, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          · intro β _ hβα
            refine Finset.sum_eq_zero fun j' _ => ?_
            simp [Ne.symm hβα]
          · intro h; exact absurd (Finset.mem_univ α) h
        rw [hstep]
        calc
          ∑ j : BulkOut α, ∑ j' : BulkOut α, ∑ i : BulkIn α,
              star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩
            = ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ j' : BulkOut α,
                star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩ := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i : BulkIn α, ∑ j : BulkOut α, ∑ j' : BulkOut α,
                star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩ :=
              Finset.sum_comm
      have hrhs : (∑ p : Σ α : Sector, BulkIn α,
            star (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.1 = h.symm ▸ p.2 then x ⟨c.1, c.2.2⟩ else 0
              else 0) ⬝ᵥ
            ρ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.1 = h.symm ▸ p.2 then x ⟨c.1, c.2.2⟩ else 0
              else 0)) =
          ∑ α : Sector, ∑ i : BulkIn α, ∑ j : BulkOut α, ∑ j' : BulkOut α,
            star (x ⟨α, j⟩) * ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * x ⟨α, j'⟩ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [↓reduceDIte, ↓reduceIte]
            rw [Finset.sum_eq_single α]
            · rw [Finset.sum_eq_single i]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j' _ => by simp [mul_assoc]
              · intro i' _ hi'i
                refine Finset.sum_eq_zero fun j' _ => by simp [hi'i]
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro β _ hβα
              refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
              simp [hβα]
            · intro h; exact absurd (Finset.mem_univ α) h
          · intro i' _ hi'i
            refine Finset.sum_eq_zero fun j _ => by simp [hi'i]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro β _ hβα
          refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j _ => ?_
          simp [hβα]
        · intro h; exact absurd (Finset.mem_univ α) h
      exact hlhs.trans hrhs.symm
    rw [hquad]
    exact Finset.sum_nonneg fun p _ => hpsd.2 _

def algStateOut (ρ : MState (CodeIdx BulkIn BulkOut)) : MState (BulkOutIdx BulkOut) where
  M := ⟨algMatOut ρ, (algMatOut_posSemidef ρ).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (algMatOut_posSemidef ρ)
  tr := by
    change (algMatOut ρ).trace.re = 1
    have htr : (algMatOut ρ).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma, Fintype.sum_prod_type, algMatOut,
        ↓reduceDIte]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact Finset.sum_comm (s := (Finset.univ : Finset (BulkOut α)))
        (t := (Finset.univ : Finset (BulkIn α)))
        (f := fun j i => ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j)⟩)
    rw [htr]
    exact ρ.tr

private theorem mstate_diag_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (x : d) : 0 ≤ (ρ.m x x).re := by
  let v : d → ℂ := fun y => if y = x then 1 else 0
  have h := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp ρ.psd).2 v
  have hval : star v ⬝ᵥ ρ.m.mulVec v = ρ.m x x := by
    simp [v, dotProduct, Matrix.mulVec]
  rw [hval] at h
  exact (Complex.le_def.mp h).1

def sectorProb (ρ : MState (CodeIdx BulkIn BulkOut)) : ProbDistribution Sector :=
  ProbDistribution.mk'
    (fun α => ∑ p : BulkIn α × BulkOut α, (ρ.m ⟨α, p⟩ ⟨α, p⟩).re)
    (fun α => Finset.sum_nonneg fun p _ => mstate_diag_nonneg ρ ⟨α, p⟩)
    (by
      have htr : ρ.m.trace.re = 1 := ρ.tr
      simpa only [Matrix.trace, Matrix.diag, Fintype.sum_sigma, Complex.re_sum] using htr)

private def sectorBlockIn (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    Matrix (BulkIn α) (BulkIn α) ℂ :=
  fun i i' => (algStateIn ρ).m ⟨α, i⟩ ⟨α, i'⟩

private theorem sectorBlockIn_posSemidef (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    (sectorBlockIn ρ α).PosSemidef := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp (algStateIn ρ).psd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i i'
    have hH := congrFun₂ (algStateIn ρ).Hermitian.eq ⟨α, i⟩ ⟨α, i'⟩
    simpa [sectorBlockIn, Matrix.conjTranspose_apply] using hH
  · let y : BulkInIdx BulkIn → ℂ := fun p => if h : p.1 = α then x (h ▸ p.2) else 0
    have heq : star x ⬝ᵥ (sectorBlockIn ρ α).mulVec x = star y ⬝ᵥ (algStateIn ρ).m.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma, y]
      symm
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [↓reduceDIte]
        rw [Finset.sum_eq_single α]
        · simp [sectorBlockIn]
        · intro β _ hβα
          refine Finset.sum_eq_zero fun i' _ => by simp [hβα]
        · intro h; exact absurd (Finset.mem_univ α) h
      · intro β _ hβα
        refine Finset.sum_eq_zero fun i _ => by simp [hβα]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [heq]
    exact hpsd.2 y

private theorem sectorBlockIn_trace (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    (sectorBlockIn ρ α).trace.re = (sectorProb ρ α : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, sectorBlockIn, algStateIn, MState.m, HermitianMat.mat_mk,
    algMatIn, ↓reduceDIte, Complex.re_sum, sectorProb, ProbDistribution.mk'_coe,
    Fintype.sum_prod_type]

def sectorStateIn [∀ α, Nonempty (BulkIn α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) : MState (BulkIn α) :=
  if h : 0 < (sectorProb ρ α : ℝ) then
    { M := ⟨(((sectorProb ρ α : ℝ)⁻¹ : ℝ) : ℂ) • sectorBlockIn ρ α, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (sectorBlockIn_posSemidef ρ α).isHermitian.eq]⟩
      nonneg := HermitianMat.zero_le_iff.mpr
        ((sectorBlockIn_posSemidef ρ α).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr h.le)))
      tr := by
        change ((((sectorProb ρ α : ℝ)⁻¹ : ℝ) : ℂ) • sectorBlockIn ρ α).trace.re = 1
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sectorBlockIn_trace ρ α]
        exact inv_mul_cancel₀ h.ne' }
  else
    MState.uniform

private def sectorBlockOut (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    Matrix (BulkOut α) (BulkOut α) ℂ :=
  fun j j' => (algStateOut ρ).m ⟨α, j⟩ ⟨α, j'⟩

private theorem sectorBlockOut_posSemidef (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    (sectorBlockOut ρ α).PosSemidef := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp (algStateOut ρ).psd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext j j'
    have hH := congrFun₂ (algStateOut ρ).Hermitian.eq ⟨α, j⟩ ⟨α, j'⟩
    simpa [sectorBlockOut, Matrix.conjTranspose_apply] using hH
  · let y : BulkOutIdx BulkOut → ℂ := fun p => if h : p.1 = α then x (h ▸ p.2) else 0
    have heq : star x ⬝ᵥ (sectorBlockOut ρ α).mulVec x = star y ⬝ᵥ (algStateOut ρ).m.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma, y]
      symm
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [↓reduceDIte]
        rw [Finset.sum_eq_single α]
        · simp [sectorBlockOut]
        · intro β _ hβα
          refine Finset.sum_eq_zero fun j' _ => by simp [hβα]
        · intro h; exact absurd (Finset.mem_univ α) h
      · intro β _ hβα
        refine Finset.sum_eq_zero fun j _ => by simp [hβα]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [heq]
    exact hpsd.2 y

private theorem sectorBlockOut_trace (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) :
    (sectorBlockOut ρ α).trace.re = (sectorProb ρ α : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, sectorBlockOut, algStateOut, MState.m, HermitianMat.mat_mk,
    algMatOut, ↓reduceDIte, Complex.re_sum, sectorProb, ProbDistribution.mk'_coe,
    Fintype.sum_prod_type]
  exact Finset.sum_comm (f := fun j i => (ρ.m ⟨α, (i, j)⟩ ⟨α, (i, j)⟩).re)

def sectorStateOut [∀ α, Nonempty (BulkOut α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) (α : Sector) : MState (BulkOut α) :=
  if h : 0 < (sectorProb ρ α : ℝ) then
    { M := ⟨(((sectorProb ρ α : ℝ)⁻¹ : ℝ) : ℂ) • sectorBlockOut ρ α, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (sectorBlockOut_posSemidef ρ α).isHermitian.eq]⟩
      nonneg := HermitianMat.zero_le_iff.mpr
        ((sectorBlockOut_posSemidef ρ α).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr h.le)))
      tr := by
        change ((((sectorProb ρ α : ℝ)⁻¹ : ℝ) : ℂ) • sectorBlockOut ρ α).trace.re = 1
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sectorBlockOut_trace ρ α]
        exact inv_mul_cancel₀ h.ne' }
  else
    MState.uniform

theorem exp_val_centerHerm (ρ : MState (CodeIdx BulkIn BulkOut)) (c : Sector → ℝ) :
    ρ.exp_val (centerHerm c) = ∑ α : Sector, (sectorProb ρ α : ℝ) * c α := by
  sorry

theorem algebraicEntropyIn_eq_shannon_add_avg [∀ α, Nonempty (BulkIn α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Sᵥₙ (algStateIn ρ) =
      Hₛ (sectorProb ρ) + ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α) := by
  sorry

theorem algebraicEntropyOut_eq_shannon_add_avg [∀ α, Nonempty (BulkOut α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Sᵥₙ (algStateOut ρ) =
      Hₛ (sectorProb ρ) + ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateOut ρ α) := by
  sorry

theorem algebraicRelativeEntIn_eq_classical_add_avg [∀ α, Nonempty (BulkIn α)]
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) :
    qRelativeEnt (algStateIn ρ) (algStateIn σ) =
      qRelativeEnt (MState.ofClassical (sectorProb ρ)) (MState.ofClassical (sectorProb σ)) +
        ∑ α : Sector,
          ENNReal.ofReal (sectorProb ρ α : ℝ) *
            qRelativeEnt (sectorStateIn ρ α) (sectorStateIn σ α) := by
  sorry

theorem algebraicRelativeEntOut_eq_classical_add_avg [∀ α, Nonempty (BulkOut α)]
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) :
    qRelativeEnt (algStateOut ρ) (algStateOut σ) =
      qRelativeEnt (MState.ofClassical (sectorProb ρ)) (MState.ofClassical (sectorProb σ)) +
        ∑ α : Sector,
          ENNReal.ofReal (sectorProb ρ α : ℝ) *
            qRelativeEnt (sectorStateOut ρ α) (sectorStateOut σ α) := by
  sorry

end AlgebraicStates

section SubalgebraCodes

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SubalgebraCode
    (A Abar Sector : Type*)
    [Fintype A] [DecidableEq A]
    [Fintype Abar] [DecidableEq Abar]
    [Fintype Sector] [DecidableEq Sector]
    (BulkIn BulkOut : Sector → Type*)
    [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
    [∀ α, Fintype (BulkOut α)] [∀ α, DecidableEq (BulkOut α)] where
  V : Matrix (A × Abar) (CodeIdx BulkIn BulkOut) ℂ
  isometry : Vᴴ * V = 1

variable {A Abar Sector : Type*}
  [Fintype A] [DecidableEq A]
  [Fintype Abar] [DecidableEq Abar]
  [Fintype Sector] [DecidableEq Sector]
  {BulkIn BulkOut : Sector → Type*}
  [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
  [∀ α, Fintype (BulkOut α)] [∀ α, DecidableEq (BulkOut α)]

def SubalgebraCode.encode (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (ρ : MState (CodeIdx BulkIn BulkOut)) : MState (A × Abar) :=
  ρ.conj_isometry C.V C.isometry

def SubalgebraCode.boundaryStateA (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (ρ : MState (CodeIdx BulkIn BulkOut)) : MState A :=
  (C.encode ρ).traceRight

def SubalgebraCode.boundaryStateAbar (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (ρ : MState (CodeIdx BulkIn BulkOut)) : MState Abar :=
  (C.encode ρ).traceLeft

def SubalgebraCode.ReconstructsIn (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  ∀ O : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ,
    IsInBulkAlgebra O →
    ∃ O_A : Matrix A A ℂ,
      (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = C.V * O ∧
      (O_Aᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = C.V * Oᴴ

def SubalgebraCode.ReconstructsOut (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  ∀ O' : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ,
    IsInCommutant O' →
    ∃ O_Abar : Matrix Abar Abar ℂ,
      ((1 : Matrix A A ℂ) ⊗ₖ O_Abar) * C.V = C.V * O' ∧
      ((1 : Matrix A A ℂ) ⊗ₖ O_Abarᴴ) * C.V = C.V * O'ᴴ

def SubalgebraCode.HasComplementaryRecovery
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  C.ReconstructsIn ∧ C.ReconstructsOut

def SubalgebraCode.CompressesOutToCommutant
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  ∀ X : Matrix Abar Abar ℂ,
    IsInCommutant (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V)

def SubalgebraCode.CompressesInToAlgebra
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  ∀ X : Matrix A A ℂ,
    IsInBulkAlgebra (C.Vᴴ * (X ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V)

def SubalgebraCode.HasAreaOperatorEntropySplit
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  ∃ L_A : HermitianMat (CodeIdx BulkIn BulkOut) ℂ,
    IsInCenter L_A.mat ∧
    0 ≤ L_A ∧
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L_A + Sᵥₙ (algStateIn ρ)) ∧
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateAbar ρ) = ρ.exp_val L_A + Sᵥₙ (algStateOut ρ))

def SubalgebraCode.HasRelativeEntropyEquality
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) : Prop :=
  (∀ ρ σ : MState (CodeIdx BulkIn BulkOut),
    qRelativeEnt (C.boundaryStateA ρ) (C.boundaryStateA σ) =
      qRelativeEnt (algStateIn ρ) (algStateIn σ)) ∧
  (∀ ρ σ : MState (CodeIdx BulkIn BulkOut),
    qRelativeEnt (C.boundaryStateAbar ρ) (C.boundaryStateAbar σ) =
      qRelativeEnt (algStateOut ρ) (algStateOut σ))

def SubalgebraCode.sectorBasisStateA (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (α : Sector) (i : BulkIn α) (j : BulkOut α) : MState A :=
  C.boundaryStateA (MState.pure (Ket.basis ⟨α, (i, j)⟩))

def SubalgebraCode.sectorAncillaA [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) (α : Sector) : MState A :=
  C.sectorBasisStateA α (Classical.arbitrary (BulkIn α)) (Classical.arbitrary (BulkOut α))

def SubalgebraCode.sectorAreaCoeff [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) (α : Sector) : ℝ :=
  Sᵥₙ (C.sectorAncillaA α)

def SubalgebraCode.areaOperator [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    HermitianMat (CodeIdx BulkIn BulkOut) ℂ :=
  centerHerm C.sectorAreaCoeff

theorem reconstructsIn_iff_compressesOutToCommutant [∀ α, Nonempty (BulkIn α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    C.ReconstructsIn ↔ C.CompressesOutToCommutant := by
  sorry

theorem reconstructsOut_iff_compressesInToAlgebra [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    C.ReconstructsOut ↔ C.CompressesInToAlgebra := by
  sorry

theorem sectorAreaCoeff_eq_of_basis [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (hrec : C.HasComplementaryRecovery)
    (α : Sector) (i : BulkIn α) (j : BulkOut α) :
    Sᵥₙ (C.sectorBasisStateA α i j) = C.sectorAreaCoeff α ∧
    Sᵥₙ (C.boundaryStateAbar (MState.pure (Ket.basis ⟨α, (i, j)⟩))) = C.sectorAreaCoeff α := by
  sorry

theorem complementaryRecovery_areaOperator_entropy_and_relative_entropy
    [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (hrec : C.HasComplementaryRecovery) :
    IsInCenter C.areaOperator.mat ∧
    0 ≤ C.areaOperator ∧
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val C.areaOperator + Sᵥₙ (algStateIn ρ)) ∧
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateAbar ρ) = ρ.exp_val C.areaOperator + Sᵥₙ (algStateOut ρ)) ∧
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) =
        (∑ α : Sector, (sectorProb ρ α : ℝ) * C.sectorAreaCoeff α) +
          Hₛ (sectorProb ρ) +
          ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α)) ∧
    C.HasRelativeEntropyEquality ∧
    (∀ L' : HermitianMat (CodeIdx BulkIn BulkOut) ℂ,
      (∀ ρ : MState (CodeIdx BulkIn BulkOut),
        Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L' + Sᵥₙ (algStateIn ρ)) →
      L' = C.areaOperator) := by
  sorry

theorem harlow_theorem_1_1_equivalence
    [Nonempty Sector] [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (C.HasComplementaryRecovery ↔ C.HasAreaOperatorEntropySplit) ∧
    (C.HasAreaOperatorEntropySplit ↔ C.HasRelativeEntropyEquality) ∧
    (C.HasComplementaryRecovery ↔ C.HasRelativeEntropyEquality) := by
  sorry

theorem areaOperator_forced_central_and_nonneg
    [Nonempty Sector] [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (L : HermitianMat (CodeIdx BulkIn BulkOut) ℂ)
    (hA : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L + Sᵥₙ (algStateIn ρ))
    (hAbar : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateAbar ρ) = ρ.exp_val L + Sᵥₙ (algStateOut ρ)) :
    C.HasComplementaryRecovery ∧ IsInCenter L.mat ∧ 0 ≤ L ∧ L = C.areaOperator := by
  sorry

end SubalgebraCodes

section ThreeQutritSpecialization

open FourQutritPerfectTensor ThreeQutritErasureCode ThreeQutritBulkEntropy

abbrev ThreeQutritCodeIdx :=
  CodeIdx (fun _ : Unit => Qutrit) (fun _ : Unit => Unit)

def threeQutritCodeEquiv : ThreeQutritCodeIdx ≃ Qutrit where
  toFun x := x.2.1
  invFun a := ⟨(), (a, ())⟩
  left_inv x := by rcases x with ⟨⟨⟩, ⟨a, ⟨⟩⟩⟩; rfl
  right_inv _ := rfl

def liftQutritState (ρ : MState Qutrit) : MState ThreeQutritCodeIdx :=
  ρ.relabel threeQutritCodeEquiv

def threeQutritSubalgebraCode (k : Fin 3) :
    SubalgebraCode Pair Qutrit Unit (fun _ => Qutrit) (fun _ => Unit) where
  V x c := encoder (split k x) c.2.1
  isometry := by
    ext ⟨⟨⟩, ⟨a, ⟨⟩⟩⟩ ⟨⟨⟩, ⟨b, ⟨⟩⟩⟩
    have hiso := congrFun₂ encoder_isometry a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hiso
    change (∑ x : Pair × Qutrit, star (encoder (split k x) a) * encoder (split k x) b) =
      if (⟨(), (a, ())⟩ : ThreeQutritCodeIdx) = ⟨(), (b, ())⟩ then 1 else 0
    have hsum : (∑ x : Pair × Qutrit, star (encoder (split k x) a) * encoder (split k x) b) =
        ∑ y : Triple, star (encoder y a) * encoder y b :=
      (split k).sum_comp (fun y => star (encoder y a) * encoder y b)
    rw [hsum, hiso]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

theorem threeQutritSubalgebraCode_hasComplementaryRecovery (k : Fin 3) :
    (threeQutritSubalgebraCode k).HasComplementaryRecovery := by
  sorry

theorem threeQutritSubalgebraCode_boundaryStateA (k : Fin 3) (ρ : MState Qutrit) :
    (threeQutritSubalgebraCode k).boundaryStateA (liftQutritState ρ) =
      reduced (.pairMissing k) ρ := by
  sorry

theorem threeQutritSubalgebraCode_boundaryStateAbar (k : Fin 3) (ρ : MState Qutrit) :
    (threeQutritSubalgebraCode k).boundaryStateAbar (liftQutritState ρ) =
      reduced (.single k) ρ := by
  sorry

theorem threeQutritSubalgebraCode_areaCoeff (k : Fin 3) :
    (threeQutritSubalgebraCode k).sectorAreaCoeff () = Real.log 3 := by
  sorry

theorem threeQutrit_entropy_and_relative_entropy_from_general
    (k : Fin 3) (ρ σ : MState Qutrit) :
    Sᵥₙ (reduced (.pairMissing k) ρ) = Real.log 3 + Sᵥₙ ρ ∧
    Sᵥₙ (reduced (.single k) ρ) = Real.log 3 ∧
    qRelativeEnt (reduced (.pairMissing k) ρ) (reduced (.pairMissing k) σ) =
      qRelativeEnt ρ σ := by
  sorry

end ThreeQutritSpecialization

section MultiSectorNonScalarWitness

abbrev TwoSectorBoundary := Fin 2 × (Fin 2 × Fin 2)

abbrev TwoSectorCodeIdx :=
  CodeIdx (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2)

def twoSectorEncoder :
    Matrix (TwoSectorBoundary × TwoSectorBoundary) TwoSectorCodeIdx ℂ
  | ((α, (i, r)), (β, (j, s))), ⟨γ, (i', j')⟩ =>
    if α = γ ∧ β = γ ∧ i = i' ∧ j = j' then
      if γ = 0 then
        if r = 0 ∧ s = 0 then 1 else 0
      else
        if r = s then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    else 0

def twoSectorNonScalarCode :
    SubalgebraCode TwoSectorBoundary TwoSectorBoundary (Fin 2)
      (fun _ => Fin 2) (fun _ => Fin 2) where
  V := twoSectorEncoder
  isometry := by
    ext ⟨γ₁, ⟨i₁, j₁⟩⟩ ⟨γ₂, ⟨i₂, j₂⟩⟩
    change (∑ x : TwoSectorBoundary × TwoSectorBoundary,
        star (twoSectorEncoder x ⟨γ₁, (i₁, j₁)⟩) * twoSectorEncoder x ⟨γ₂, (i₂, j₂)⟩) =
      if (⟨γ₁, (i₁, j₁)⟩ : TwoSectorCodeIdx) = ⟨γ₂, (i₂, j₂)⟩ then 1 else 0
    by_cases h : (⟨γ₁, (i₁, j₁)⟩ : TwoSectorCodeIdx) = ⟨γ₂, (i₂, j₂)⟩
    · cases h
      simp only [↓reduceIte, Fintype.sum_prod_type, twoSectorEncoder]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      fin_cases γ₁ <;> fin_cases i₁ <;> fin_cases j₁ <;>
        simp [Fin.sum_univ_two, hsq]
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨⟨α, ⟨i, r⟩⟩, ⟨β, ⟨j, s⟩⟩⟩
      simp only [twoSectorEncoder]
      by_cases h1 : α = γ₁ ∧ β = γ₁ ∧ i = i₁ ∧ j = j₁
      · by_cases h2 : α = γ₂ ∧ β = γ₂ ∧ i = i₂ ∧ j = j₂
        · exfalso
          apply h
          rcases h1 with ⟨rfl, _, rfl, rfl⟩
          rcases h2 with ⟨rfl, _, rfl, rfl⟩
          rfl
        · simp [h2]
      · simp [h1]

def twoSectorState0 : MState TwoSectorCodeIdx :=
  MState.pure (Ket.basis ⟨0, (0, 0)⟩)

def twoSectorState1 : MState TwoSectorCodeIdx :=
  MState.pure (Ket.basis ⟨1, (0, 0)⟩)

def twoSectorSuperpositionKet : Ket TwoSectorCodeIdx where
  vec c :=
    if c = ⟨0, (0, 0)⟩ ∨ c = ⟨1, (0, 0)⟩ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
  normalized' := by
    have hnorm : ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹)‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, Fin.reduceEq, and_true, true_and,
      false_and, or_false, false_or, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
      add_zero, hnorm]
    norm_num

def twoSectorSuperpositionState : MState TwoSectorCodeIdx :=
  MState.pure twoSectorSuperpositionKet

theorem twoSectorNonScalarCode_hasComplementaryRecovery :
    twoSectorNonScalarCode.HasComplementaryRecovery := by
  sorry

theorem twoSectorNonScalarCode_areaCoeffs :
    twoSectorNonScalarCode.sectorAreaCoeff 0 = 0 ∧
    twoSectorNonScalarCode.sectorAreaCoeff 1 = Real.log 2 := by
  sorry

theorem twoSectorNonScalarCode_areaOperator_not_scalar :
    ¬ ∃ z : ℂ, twoSectorNonScalarCode.areaOperator.mat =
      z • (1 : Matrix TwoSectorCodeIdx TwoSectorCodeIdx ℂ) := by
  sorry

theorem twoSectorNonScalarCode_state_dependent_area_and_mixing :
    twoSectorState0.exp_val twoSectorNonScalarCode.areaOperator = 0 ∧
    twoSectorState1.exp_val twoSectorNonScalarCode.areaOperator = Real.log 2 ∧
    twoSectorState0.exp_val twoSectorNonScalarCode.areaOperator ≠
      twoSectorState1.exp_val twoSectorNonScalarCode.areaOperator ∧
    twoSectorSuperpositionState.exp_val twoSectorNonScalarCode.areaOperator =
      (1 / 2 : ℝ) * Real.log 2 ∧
    Sᵥₙ (algStateIn twoSectorSuperpositionState) = Real.log 2 ∧
    Sᵥₙ (twoSectorNonScalarCode.boundaryStateA twoSectorSuperpositionState) =
      (3 / 2 : ℝ) * Real.log 2 := by
  sorry

theorem twoSectorNonScalarCode_relative_entropy_witnesses :
    qRelativeEnt
      (twoSectorNonScalarCode.boundaryStateA twoSectorState0)
      (twoSectorNonScalarCode.boundaryStateA twoSectorSuperpositionState) =
      ENNReal.ofReal (Real.log 2) ∧
    qRelativeEnt
      (twoSectorNonScalarCode.boundaryStateA twoSectorState0)
      (twoSectorNonScalarCode.boundaryStateA twoSectorState1) = ⊤ := by
  sorry

end MultiSectorNonScalarWitness

section OneSidedNegativeControl

def oneSidedCode :
    SubalgebraCode (Fin 2 × Fin 2) Unit Unit (fun _ => Fin 2) (fun _ => Fin 2) where
  V x c := if x.1 = c.2 then 1 else 0
  isometry := by
    ext ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩
    change (∑ x : (Fin 2 × Fin 2) × Unit,
        star (if x.1 = p then (1 : ℂ) else 0) * (if x.1 = q then (1 : ℂ) else 0)) =
      if (⟨(), p⟩ : CodeIdx (fun _ : Unit => Fin 2) (fun _ : Unit => Fin 2)) = ⟨(), q⟩ then 1 else 0
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hpq : p = q
    · subst hpq
      simp
    · have hne : (⟨(), p⟩ : CodeIdx (fun _ : Unit => Fin 2) (fun _ : Unit => Fin 2)) ≠ ⟨(), q⟩ := by
        intro h
        apply hpq
        cases h
        rfl
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2
      · exfalso
        exact hpq (h1.symm.trans h2)
      · simp
      · simp
      · simp

theorem oneSidedCode_reconstructsIn_but_fails_complementary_rt_jlms :
    oneSidedCode.ReconstructsIn ∧
    ¬ oneSidedCode.ReconstructsOut ∧
    ¬ oneSidedCode.HasComplementaryRecovery ∧
    ¬ oneSidedCode.HasAreaOperatorEntropySplit ∧
    ¬ oneSidedCode.HasRelativeEntropyEquality := by
  sorry

end OneSidedNegativeControl

assert_pure_kernel embedIn
assert_pure_kernel embedOut
assert_pure_kernel embedCenter
assert_pure_kernel centerHerm
assert_pure_kernel IsInBulkAlgebra
assert_pure_kernel IsInCommutant
assert_pure_kernel IsInCenter
assert_pure_kernel algStateIn
assert_pure_kernel algStateOut
assert_pure_kernel sectorProb
assert_pure_kernel sectorStateIn
assert_pure_kernel sectorStateOut
assert_pure_kernel SubalgebraCode
assert_pure_kernel SubalgebraCode.encode
assert_pure_kernel SubalgebraCode.boundaryStateA
assert_pure_kernel SubalgebraCode.boundaryStateAbar
assert_pure_kernel SubalgebraCode.ReconstructsIn
assert_pure_kernel SubalgebraCode.ReconstructsOut
assert_pure_kernel SubalgebraCode.HasComplementaryRecovery
assert_pure_kernel SubalgebraCode.CompressesOutToCommutant
assert_pure_kernel SubalgebraCode.CompressesInToAlgebra
assert_pure_kernel SubalgebraCode.HasAreaOperatorEntropySplit
assert_pure_kernel SubalgebraCode.HasRelativeEntropyEquality
assert_pure_kernel SubalgebraCode.sectorBasisStateA
assert_pure_kernel SubalgebraCode.sectorAncillaA
assert_pure_kernel SubalgebraCode.sectorAreaCoeff
assert_pure_kernel SubalgebraCode.areaOperator
assert_pure_kernel threeQutritCodeEquiv
assert_pure_kernel liftQutritState
assert_pure_kernel threeQutritSubalgebraCode
assert_pure_kernel twoSectorEncoder
assert_pure_kernel twoSectorNonScalarCode
assert_pure_kernel twoSectorState0
assert_pure_kernel twoSectorState1
assert_pure_kernel twoSectorSuperpositionKet
assert_pure_kernel twoSectorSuperpositionState
assert_pure_kernel oneSidedCode

end PhysProof.OperatorAlgebraAreaOperator
