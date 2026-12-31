import PhysProof.QuantumInfo.DPI
import PhysProof.Foundations.Pregeometry.ThreeQutritBulkEntropy
import PhysProof.Foundations.Pregeometry.ThreeQutritOperatorReconstruction
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! Code-defined area operator — Finite-dim multi-sector isometric codes (nonempty sectors/blocks) on MState: complementary recovery iff central-L_A split iff relative-entropy equality; L_A is not geometric area until geometry is given. -/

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

private def singleInMat (α : Sector) (i₁ i₂ : BulkIn α) :
    ∀ γ : Sector, Matrix (BulkIn γ) (BulkIn γ) ℂ :=
  fun γ => if h : γ = α then h ▸ Matrix.single i₁ i₂ (1 : ℂ) else 0

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
  [∀ α, Fintype (BulkOut α)] in
private theorem embedIn_same (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) (α : Sector)
    (i i' : BulkIn α) (j j' : BulkOut α) :
    embedIn f ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = if j = j' then f α i i' else 0 := by
  simp [embedIn]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, DecidableEq (BulkIn α)]
  [∀ α, Fintype (BulkOut α)] in
private theorem embedIn_ne {f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ} {α β : Sector} (h : α ≠ β)
    (p : BulkIn α × BulkOut α) (q : BulkIn β × BulkOut β) :
    embedIn f ⟨α, p⟩ ⟨β, q⟩ = 0 := by
  simp [embedIn, h]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)]
  [∀ α, DecidableEq (BulkOut α)] in
private theorem embedOut_same (g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ) (α : Sector)
    (i i' : BulkIn α) (j j' : BulkOut α) :
    embedOut g ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = if i = i' then g α j j' else 0 := by
  simp [embedOut]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)]
  [∀ α, DecidableEq (BulkOut α)] in
private theorem embedOut_ne {g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ} {α β : Sector} (h : α ≠ β)
    (p : BulkIn α × BulkOut α) (q : BulkIn β × BulkOut β) :
    embedOut g ⟨α, p⟩ ⟨β, q⟩ = 0 := by
  simp [embedOut, h]

private theorem embedIn_mul_embedOut_comm (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ)
    (g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ) :
    embedIn f * embedOut g = embedOut g * embedIn f := by
  apply Matrix.ext
  rintro ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hαβ : α = β
  · subst hαβ
    rw [Finset.sum_eq_single α, Finset.sum_eq_single α]
    · simp only [embedIn_same, embedOut_same, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j']
            · simp [mul_comm]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ j') h
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by
          by_cases hj : j = l <;> simp [hk]
      · intro h; exact absurd (Finset.mem_univ i') h
    · intro γ _ hγα
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedOut_ne (Ne.symm hγα)]
    · intro h; exact absurd (Finset.mem_univ α) h
    · intro γ _ hγα
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedIn_ne (Ne.symm hγα)]
    · intro h; exact absurd (Finset.mem_univ α) h
  · have h1 : ∀ γ, ∑ k : BulkIn γ, ∑ l : BulkOut γ,
        embedIn f ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * embedOut g ⟨γ, (k, l)⟩ ⟨β, (i', j')⟩ = 0 := fun γ => by
      by_cases hαγ : α = γ
      · subst hαγ
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp [embedOut_ne hαβ]
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp [embedIn_ne hαγ]
    have h2 : ∀ γ, ∑ k : BulkIn γ, ∑ l : BulkOut γ,
        embedOut g ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * embedIn f ⟨γ, (k, l)⟩ ⟨β, (i', j')⟩ = 0 := fun γ => by
      by_cases hαγ : α = γ
      · subst hαγ
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp [embedIn_ne hαβ]
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp [embedOut_ne hαγ]
    simp [h1, h2]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
private theorem singleInMat_eq (α : Sector) (i₁ i₂ : BulkIn α) :
    singleInMat (BulkIn := BulkIn) α i₁ i₂ α = Matrix.single i₁ i₂ (1 : ℂ) := by
  simp [singleInMat]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
private theorem singleInMat_ne (α : Sector) (i₁ i₂ : BulkIn α) {γ : Sector} (h : γ ≠ α) :
    singleInMat (BulkIn := BulkIn) α i₁ i₂ γ = 0 := by
  simp [singleInMat, h]

private theorem embedIn_singleInMat_mul (α : Sector) (i₁ i₂ : BulkIn α)
    (Y : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)
    (x y : CodeIdx BulkIn BulkOut) :
    (embedIn (BulkOut := BulkOut) (singleInMat α i₁ i₂) * Y) x y =
      if h : x.1 = α then
        if h ▸ x.2.1 = i₁ then Y ⟨α, (i₂, h ▸ x.2.2)⟩ y else 0
      else 0 := by
  rcases x with ⟨γ, ⟨i, j⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hγα : γ = α
  · subst hγα
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single γ]
    · simp only [embedIn_same, singleInMat_eq, Matrix.single_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j]
        · by_cases hi : i = i₁
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by
          by_cases hj : j = l <;> simp [hj, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · intro δ _ hδγ
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedIn_ne (Ne.symm hδγ)]
    · intro h; exact absurd (Finset.mem_univ γ) h
  · simp only [hγα, ↓reduceDIte]
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hγδ : γ = δ
    · subst hγδ
      simp [embedIn_same, singleInMat_ne α i₁ i₂ hγα]
    · simp [embedIn_ne hγδ]

private theorem mul_embedIn_singleInMat (α : Sector) (i₁ i₂ : BulkIn α)
    (Y : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)
    (x y : CodeIdx BulkIn BulkOut) :
    (Y * embedIn (BulkOut := BulkOut) (singleInMat α i₁ i₂)) x y =
      if h : y.1 = α then
        if h ▸ y.2.1 = i₂ then Y x ⟨α, (i₁, h ▸ y.2.2)⟩ else 0
      else 0 := by
  rcases y with ⟨γ, ⟨i, j⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hγα : γ = α
  · subst hγα
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single γ]
    · simp only [embedIn_same, singleInMat_eq, Matrix.single_apply, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single j]
        · by_cases hi : i = i₂
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by
          by_cases hj : l = j <;> simp [hj, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · intro δ _ hδγ
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedIn_ne hδγ]
    · intro h; exact absurd (Finset.mem_univ γ) h
  · simp only [hγα, ↓reduceDIte]
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hδγ : δ = γ
    · subst hδγ
      simp [embedIn_same, singleInMat_ne α i₁ i₂ hγα]
    · simp [embedIn_ne hδγ]

private def singleOutMat (α : Sector) (j₁ j₂ : BulkOut α) :
    ∀ γ : Sector, Matrix (BulkOut γ) (BulkOut γ) ℂ :=
  fun γ => if h : γ = α then h ▸ Matrix.single j₁ j₂ (1 : ℂ) else 0

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
private theorem singleOutMat_eq (α : Sector) (j₁ j₂ : BulkOut α) :
    singleOutMat (BulkOut := BulkOut) α j₁ j₂ α = Matrix.single j₁ j₂ (1 : ℂ) := by
  simp [singleOutMat]

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
private theorem singleOutMat_ne (α : Sector) (j₁ j₂ : BulkOut α) {γ : Sector} (h : γ ≠ α) :
    singleOutMat (BulkOut := BulkOut) α j₁ j₂ γ = 0 := by
  simp [singleOutMat, h]

private theorem embedOut_singleOutMat_mul (α : Sector) (j₁ j₂ : BulkOut α)
    (X : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)
    (x y : CodeIdx BulkIn BulkOut) :
    (embedOut (BulkIn := BulkIn) (singleOutMat α j₁ j₂) * X) x y =
      if h : x.1 = α then
        if h ▸ x.2.2 = j₁ then X ⟨α, (h ▸ x.2.1, j₂)⟩ y else 0
      else 0 := by
  rcases x with ⟨γ, ⟨i, j⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hγα : γ = α
  · subst hγα
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single γ]
    · simp only [embedOut_same, singleOutMat_eq, Matrix.single_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j₂]
        · by_cases hj : j = j₁
          · subst hj; simp
          · simp [hj, Ne.symm hj]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j₂) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro δ _ hδγ
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedOut_ne (Ne.symm hδγ)]
    · intro h; exact absurd (Finset.mem_univ γ) h
  · simp only [hγα, ↓reduceDIte]
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hγδ : γ = δ
    · subst hγδ
      simp [embedOut_same, singleOutMat_ne α j₁ j₂ hγα]
    · simp [embedOut_ne hγδ]

private theorem mul_embedOut_singleOutMat (α : Sector) (j₁ j₂ : BulkOut α)
    (X : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)
    (x y : CodeIdx BulkIn BulkOut) :
    (X * embedOut (BulkIn := BulkIn) (singleOutMat α j₁ j₂)) x y =
      if h : y.1 = α then
        if h ▸ y.2.2 = j₂ then X x ⟨α, (h ▸ y.2.1, j₁)⟩ else 0
      else 0 := by
  rcases y with ⟨γ, ⟨i, j⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hγα : γ = α
  · subst hγα
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single γ]
    · simp only [embedOut_same, singleOutMat_eq, Matrix.single_apply, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j₁]
        · by_cases hj : j = j₂
          · subst hj; simp
          · simp [hj, Ne.symm hj]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro δ _ hδγ
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [embedOut_ne hδγ]
    · intro h; exact absurd (Finset.mem_univ γ) h
  · simp only [hγα, ↓reduceDIte]
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hδγ : δ = γ
    · subst hδγ
      simp [embedOut_same, singleOutMat_ne α j₁ j₂ hγα]
    · simp [embedOut_ne hδγ]

theorem isInCommutant_iff_commutes [∀ α, Nonempty (BulkIn α)]
    (Y : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInCommutant Y ↔ ∀ X, IsInBulkAlgebra X → X * Y = Y * X := by
  constructor
  · rintro ⟨g, rfl⟩ X ⟨f, rfl⟩
    exact embedIn_mul_embedOut_comm f g
  · intro hcomm
    let i₀ : ∀ α, BulkIn α := fun α => Classical.arbitrary (BulkIn α)
    refine ⟨fun α j j' => Y ⟨α, (i₀ α, j)⟩ ⟨α, (i₀ α, j')⟩, ?_⟩
    funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [embedOut, ↓reduceDIte]
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte]
        have hc := congrFun₂ (hcomm _ ⟨singleInMat α i (i₀ α), rfl⟩)
          ⟨α, (i, j)⟩ ⟨α, (i₀ α, j')⟩
        rw [embedIn_singleInMat_mul, mul_embedIn_singleInMat] at hc
        simpa using hc.symm
      · simp only [hii', ↓reduceIte]
        have hc := congrFun₂ (hcomm _ ⟨singleInMat α i i, rfl⟩)
          ⟨α, (i, j)⟩ ⟨α, (i', j')⟩
        rw [embedIn_singleInMat_mul, mul_embedIn_singleInMat] at hc
        simpa [hii', Ne.symm hii'] using hc
    · simp only [embedOut, hαβ, ↓reduceDIte]
      have hc := congrFun₂ (hcomm _ ⟨singleInMat α i i, rfl⟩)
        ⟨α, (i, j)⟩ ⟨β, (i', j')⟩
      rw [embedIn_singleInMat_mul, mul_embedIn_singleInMat] at hc
      simpa [Ne.symm hαβ] using hc

theorem isInBulkAlgebra_iff_commutes [∀ α, Nonempty (BulkOut α)]
    (X : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInBulkAlgebra X ↔ ∀ Y, IsInCommutant Y → X * Y = Y * X := by
  constructor
  · rintro ⟨f, rfl⟩ Y ⟨g, rfl⟩
    exact embedIn_mul_embedOut_comm f g
  · intro hcomm
    let j₀ : ∀ α, BulkOut α := fun α => Classical.arbitrary (BulkOut α)
    refine ⟨fun α i i' => X ⟨α, (i, j₀ α)⟩ ⟨α, (i', j₀ α)⟩, ?_⟩
    funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [embedIn, ↓reduceDIte]
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [↓reduceIte]
        have hc := congrFun₂ (hcomm _ ⟨singleOutMat α j (j₀ α), rfl⟩).symm
          ⟨α, (i, j)⟩ ⟨α, (i', j₀ α)⟩
        rw [embedOut_singleOutMat_mul, mul_embedOut_singleOutMat] at hc
        simpa using hc.symm
      · simp only [hjj', ↓reduceIte]
        have hc := congrFun₂ (hcomm _ ⟨singleOutMat α j j, rfl⟩).symm
          ⟨α, (i, j)⟩ ⟨α, (i', j')⟩
        rw [embedOut_singleOutMat_mul, mul_embedOut_singleOutMat] at hc
        simpa [hjj', Ne.symm hjj'] using hc
    · simp only [embedIn, hαβ, ↓reduceDIte]
      have hc := congrFun₂ (hcomm _ ⟨singleOutMat α j j, rfl⟩).symm
        ⟨α, (i, j)⟩ ⟨β, (i', j')⟩
      rw [embedOut_singleOutMat_mul, mul_embedOut_singleOutMat] at hc
      simpa [Ne.symm hαβ] using hc

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
theorem isInCenter_iff [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (Z : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :
    IsInCenter Z ↔ IsInBulkAlgebra Z ∧ IsInCommutant Z := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨fun α => c α • (1 : Matrix (BulkIn α) (BulkIn α) ℂ), ?_⟩,
      ⟨fun α => c α • (1 : Matrix (BulkOut α) (BulkOut α) ℂ), ?_⟩⟩
    · funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
      by_cases hαβ : α = β
      · subst hαβ
        simp only [embedCenter, embedIn, ↓reduceDIte, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, true_and]
        by_cases hii' : i = i' <;> by_cases hjj' : j = j' <;> simp [hii', hjj']
      · simp [embedCenter, embedIn, hαβ]
    · funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
      by_cases hαβ : α = β
      · subst hαβ
        simp only [embedCenter, embedOut, ↓reduceDIte, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, true_and]
        by_cases hii' : i = i' <;> by_cases hjj' : j = j' <;> simp [hii', hjj']
      · simp [embedCenter, embedOut, hαβ]
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    let i₀ : ∀ α, BulkIn α := fun α => Classical.arbitrary (BulkIn α)
    let j₀ : ∀ α, BulkOut α := fun α => Classical.arbitrary (BulkOut α)
    refine ⟨fun α => f α (i₀ α) (i₀ α), ?_⟩
    funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [embedCenter, Matrix.diagonal_apply, Sigma.mk.inj_iff, Prod.mk.injEq,
        heq_eq_eq, true_and]
      by_cases hii' : i = i'
      · subst hii'
        by_cases hjj' : j = j'
        · subst hjj'
          simp only [and_self, ↓reduceIte]
          have h2 : Z ⟨α, (i, j)⟩ ⟨α, (i, j)⟩ = g α j j := by
            have := congrFun₂ hg ⟨α, (i, j)⟩ ⟨α, (i, j)⟩
            simpa [embedOut] using this
          have h3 : Z ⟨α, (i₀ α, j)⟩ ⟨α, (i₀ α, j)⟩ = f α (i₀ α) (i₀ α) := by
            have := congrFun₂ hf ⟨α, (i₀ α, j)⟩ ⟨α, (i₀ α, j)⟩
            simpa [embedIn] using this
          have h4 : Z ⟨α, (i₀ α, j)⟩ ⟨α, (i₀ α, j)⟩ = g α j j := by
            have := congrFun₂ hg ⟨α, (i₀ α, j)⟩ ⟨α, (i₀ α, j)⟩
            simpa [embedOut] using this
          rw [h2, ← h4, h3]
        · simp only [hjj', and_false, ↓reduceIte]
          have := congrFun₂ hf ⟨α, (i, j)⟩ ⟨α, (i, j')⟩
          simpa [embedIn, hjj'] using this
      · simp only [hii', false_and, ↓reduceIte]
        have := congrFun₂ hg ⟨α, (i, j)⟩ ⟨α, (i', j')⟩
        simpa [embedOut, hii'] using this
    · have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨β, (i', j')⟩ := by
        intro h; exact hαβ (congrArg Sigma.fst h)
      have := congrFun₂ hf ⟨α, (i, j)⟩ ⟨β, (i', j')⟩
      simpa [embedIn, embedCenter, hαβ, hne] using this

omit [Fintype Sector] [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] in
theorem not_scalar_centerHerm_of_ne [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (c : Sector → ℝ) {α β : Sector} (hne : c α ≠ c β) :
    ¬ ∃ z : ℂ, (centerHerm (BulkIn := BulkIn) (BulkOut := BulkOut) c).mat =
      z • (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) := by
  rintro ⟨z, hz⟩
  let x : CodeIdx BulkIn BulkOut := ⟨α, (Classical.arbitrary _, Classical.arbitrary _)⟩
  let y : CodeIdx BulkIn BulkOut := ⟨β, (Classical.arbitrary _, Classical.arbitrary _)⟩
  have hx := congrFun₂ hz x x
  have hy := congrFun₂ hz y y
  change Matrix.diagonal (fun p : CodeIdx BulkIn BulkOut => (c p.1 : ℂ)) x x =
    (z • (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)) x x at hx
  change Matrix.diagonal (fun p : CodeIdx BulkIn BulkOut => (c p.1 : ℂ)) y y =
    (z • (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)) y y at hy
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, x, y] at hx hy
  have hEq : (c α : ℂ) = (c β : ℂ) := hx.trans hy.symm
  exact hne (Complex.ofReal_injective hEq)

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

private def blockDiagMat {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    (B : ∀ k : ι, Matrix (F k) (F k) ℂ) : Matrix (Σ k : ι, F k) (Σ k : ι, F k) ℂ
  | ⟨k₁, i₁⟩, ⟨k₂, i₂⟩ =>
    if h : k₁ = k₂ then B k₁ i₁ (h.symm ▸ i₂) else 0

private theorem blockDiagMat_same {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    (B : ∀ k : ι, Matrix (F k) (F k) ℂ) (k : ι) (i₁ i₂ : F k) :
    blockDiagMat B ⟨k, i₁⟩ ⟨k, i₂⟩ = B k i₁ i₂ := by
  simp [blockDiagMat]

private theorem blockDiagMat_ne {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    (B : ∀ k : ι, Matrix (F k) (F k) ℂ) {k₁ k₂ : ι} (h : k₁ ≠ k₂) (i₁ : F k₁) (i₂ : F k₂) :
    blockDiagMat B ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ = 0 := by
  simp [blockDiagMat, h]

private theorem blockDiagMat_conjTranspose {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    (B : ∀ k : ι, Matrix (F k) (F k) ℂ) :
    (blockDiagMat B)ᴴ = blockDiagMat (fun k => (B k)ᴴ) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  by_cases h : k₁ = k₂
  · subst h
    simp [Matrix.conjTranspose_apply, blockDiagMat_same]
  · simp [Matrix.conjTranspose_apply, blockDiagMat_ne _ h, blockDiagMat_ne _ (Ne.symm h)]

private theorem blockDiagMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ k, Fintype (F k)]
    (A B : ∀ k : ι, Matrix (F k) (F k) ℂ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun k => A k * B k) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases h : k₁ = k₂
  · subst h
    rw [blockDiagMat_same, Finset.sum_eq_single k₁]
    · simp only [blockDiagMat_same, Matrix.mul_apply]
    · intro k _ hk
      refine Finset.sum_eq_zero fun j _ => by simp [blockDiagMat_ne A (Ne.symm hk)]
    · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
  · rw [blockDiagMat_ne _ h]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hk : k₁ = k
    · subst hk; simp [blockDiagMat_ne B h]
    · simp [blockDiagMat_ne A hk]

private theorem blockDiagMat_one {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    [∀ k, DecidableEq (F k)] :
    blockDiagMat (fun k : ι => (1 : Matrix (F k) (F k) ℂ)) = 1 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  by_cases h : k₁ = k₂
  · subst h
    simp [blockDiagMat_same, Matrix.one_apply]
  · have hne : (⟨k₁, i₁⟩ : Σ k : ι, F k) ≠ ⟨k₂, i₂⟩ := fun heq => h (congrArg Sigma.fst heq)
    simp [blockDiagMat_ne _ h, Matrix.one_apply_ne hne]

private def blockDiagHerm {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    (B : ∀ k : ι, HermitianMat (F k) ℂ) : HermitianMat (Σ k : ι, F k) ℂ :=
  ⟨blockDiagMat (fun k => (B k).mat), by
    rw [Matrix.IsHermitian, blockDiagMat_conjTranspose]
    congr 1
    funext k
    exact (B k).H.eq⟩

private theorem blockDiagHerm_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ k, Fintype (F k)]
    (B : ∀ k : ι, HermitianMat (F k) ℂ) :
    (blockDiagHerm B).trace = ∑ k : ι, (B k).trace := by
  simp only [HermitianMat.trace, HermitianMat.mat, blockDiagHerm, Matrix.trace, Matrix.diag,
    Fintype.sum_sigma, blockDiagMat_same, Complex.re_sum]

private theorem blockDiagHerm_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ k, Fintype (F k)]
    (A B : ∀ k : ι, HermitianMat (F k) ℂ) :
    ⟪blockDiagHerm A, blockDiagHerm B⟫ = ∑ k : ι, ⟪A k, B k⟫ := by
  rw [HermitianMat.inner_eq_re_trace]
  change (blockDiagMat (fun k => (A k).mat) * blockDiagMat (fun k => (B k).mat)).trace.re =
    ∑ k : ι, ⟪A k, B k⟫
  rw [blockDiagMat_mul]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma, blockDiagMat_same, Complex.re_sum,
    HermitianMat.inner_eq_re_trace]

private theorem blockDiagHerm_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (B : ∀ k : ι, HermitianMat (F k) ℂ) (f : ℝ → ℝ) :
    (blockDiagHerm B).cfc f = blockDiagHerm (fun k => (B k).cfc f) := by
  let U : 𝐔[Σ k : ι, F k] :=
    ⟨blockDiagMat (fun k => (B k).H.eigenvectorUnitary.val), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        blockDiagMat_conjTranspose, blockDiagMat_mul]
      have h1 : (fun k => (B k).H.eigenvectorUnitary.val * (B k).H.eigenvectorUnitary.valᴴ) =
          fun k => (1 : Matrix (F k) (F k) ℂ) := by
        funext k
        exact Unitary.coe_mul_star_self (B k).H.eigenvectorUnitary
      rw [h1, blockDiagMat_one]⟩
  let lam : (Σ k : ι, F k) → ℝ := fun x => (B x.1).H.eigenvalues x.2
  have hdiag : Matrix.diagonal (fun x : Σ k : ι, F k => (lam x : ℂ)) =
      blockDiagMat (fun k => Matrix.diagonal (fun i : F k => ((B k).H.eigenvalues i : ℂ))) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    by_cases h : k₁ = k₂
    · subst h
      simp [blockDiagMat_same, Matrix.diagonal_apply, lam]
    · have hne : (⟨k₁, i₁⟩ : Σ k : ι, F k) ≠ ⟨k₂, i₂⟩ := fun heq => h (congrArg Sigma.fst heq)
      simp [blockDiagMat_ne _ h, Matrix.diagonal_apply_ne _ hne]
  have hspec : (blockDiagHerm B).mat =
      U.val * Matrix.diagonal (fun x => (lam x : ℂ)) * U.valᴴ := by
    change blockDiagMat (fun k => (B k).mat) = _
    rw [hdiag]
    change blockDiagMat (fun k => (B k).mat) =
      blockDiagMat (fun k => (B k).H.eigenvectorUnitary.val) *
      blockDiagMat (fun k => Matrix.diagonal (fun i : F k => ((B k).H.eigenvalues i : ℂ))) *
      (blockDiagMat (fun k => (B k).H.eigenvectorUnitary.val))ᴴ
    rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
    congr 1
    funext k
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      (B k).H.spectral_theorem
  apply HermitianMat.ext
  rw [HermitianMat.cfc_eq_of_eigenvector_basis (blockDiagHerm B) f U lam hspec]
  have hdiagf : Matrix.diagonal (fun x : Σ k : ι, F k => (f (lam x) : ℂ)) =
      blockDiagMat (fun k => Matrix.diagonal (fun i : F k => (f ((B k).H.eigenvalues i) : ℂ))) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    by_cases h : k₁ = k₂
    · subst h
      simp [blockDiagMat_same, Matrix.diagonal_apply, lam]
    · have hne : (⟨k₁, i₁⟩ : Σ k : ι, F k) ≠ ⟨k₂, i₂⟩ := fun heq => h (congrArg Sigma.fst heq)
      simp [blockDiagMat_ne _ h, Matrix.diagonal_apply_ne _ hne]
  rw [hdiagf]
  change blockDiagMat (fun k => (B k).H.eigenvectorUnitary.val) *
    blockDiagMat (fun k => Matrix.diagonal (fun i : F k => (f ((B k).H.eigenvalues i) : ℂ))) *
    (blockDiagMat (fun k => (B k).H.eigenvectorUnitary.val))ᴴ =
    blockDiagMat (fun k => ((B k).cfc f).mat)
  rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
  congr 1

private theorem blockDiagHerm_ker_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (A B : ∀ k : ι, HermitianMat (F k) ℂ) :
    (blockDiagHerm B).ker ≤ (blockDiagHerm A).ker ↔ ∀ k : ι, (B k).ker ≤ (A k).ker := by
  have hmulVec : ∀ (C : ∀ k : ι, HermitianMat (F k) ℂ) (v : (Σ k : ι, F k) → ℂ) (k : ι) (i : F k),
      (blockDiagHerm C).mat.mulVec v ⟨k, i⟩ = (C k).mat.mulVec (fun j => v ⟨k, j⟩) i := by
    intro C v k i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, blockDiagHerm, HermitianMat.mat]
    rw [Finset.sum_eq_single k]
    · simp only [blockDiagMat_same]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun j _ => by simp [blockDiagMat_ne _ (Ne.symm hk')]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  constructor
  · intro h k v hv
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    let w : EuclideanSpace ℂ (Σ j : ι, F j) :=
      WithLp.toLp 2 (fun p => if hp : p.1 = k then v.ofLp (hp ▸ p.2) else 0)
    have hwB : w ∈ (blockDiagHerm B).ker := by
      rw [HermitianMat.mem_ker_iff_mulVec_zero]
      ext ⟨k', i'⟩
      rw [hmulVec]
      by_cases hk' : k' = k
      · subst hk'
        have hfn : (fun j : F k' => w.ofLp ⟨k', j⟩) = v.ofLp := by
          funext j; simp [w]
        rw [hfn, hv]; rfl
      · have hfn : (fun j : F k' => w.ofLp ⟨k', j⟩) = 0 := by
          funext j; simp [w, hk']
        rw [hfn, Matrix.mulVec_zero]; rfl
    have hwA := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (h hwB)
    ext i
    have hi := congrFun hwA ⟨k, i⟩
    rw [hmulVec] at hi
    have hfn : (fun j : F k => w.ofLp ⟨k, j⟩) = v.ofLp := by
      funext j; simp [w]
    rw [hfn] at hi
    exact hi
  · intro h v hv
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    ext ⟨k, i⟩
    rw [hmulVec]
    let vk : EuclideanSpace ℂ (F k) := WithLp.toLp 2 (fun j => v.ofLp ⟨k, j⟩)
    have hvkB : vk ∈ (B k).ker := by
      rw [HermitianMat.mem_ker_iff_mulVec_zero]
      ext j
      have hj := congrFun hv ⟨k, j⟩
      rwa [hmulVec] at hj
    have hvkA := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (h k hvkB)
    exact congrFun hvkA i

private theorem cfc_smul {d : Type*} [Fintype d] [DecidableEq d]
    (c : ℝ) (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (c • A).cfc f = A.cfc (fun x => f (c * x)) := by
  have hspec : (c • A).mat =
      A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => ((c * A.H.eigenvalues i : ℝ) : ℂ)) *
      A.H.eigenvectorUnitary.valᴴ := by
    have hA : A.mat = A.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) *
        A.H.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        A.H.spectral_theorem
    rw [HermitianMat.mat_smul]
    conv_lhs => rw [hA]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  apply HermitianMat.ext
  rw [HermitianMat.cfc_eq_of_eigenvector_basis (c • A) f A.H.eigenvectorUnitary
    (fun i => c * A.H.eigenvalues i) hspec]
  exact (HermitianMat.cfc_mat_eq A (fun x => f (c * x))).symm

private theorem negMulLog_mul_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = x * Real.negMulLog y + y * Real.negMulLog x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · simp only [Real.negMulLog, Real.log_mul hx0 hy0]
      ring

private theorem trace_cfc_negMulLog_smul {d : Type*} [Fintype d] [DecidableEq d]
    (p : Prob) (τ : MState d) :
    (((p : ℝ) • τ.M).cfc Real.negMulLog).trace = H₁ p + (p : ℝ) * Sᵥₙ τ := by
  rw [cfc_smul, HermitianMat.trace_cfc_eq]
  have hterm : ∀ i : d, Real.negMulLog ((p : ℝ) * τ.M.H.eigenvalues i) =
      (p : ℝ) * Real.negMulLog (τ.M.H.eigenvalues i) +
      τ.M.H.eigenvalues i * Real.negMulLog (p : ℝ) := fun i =>
    negMulLog_mul_of_nonneg p.property.1 (τ.psd.eigenvalues_nonneg i)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    HermitianMat.sum_eigenvalues_eq_trace, τ.tr, one_mul]
  change (p : ℝ) * Sᵥₙ τ + H₁ p = H₁ p + (p : ℝ) * Sᵥₙ τ
  ring

private theorem cfc_zero_of_zero {d : Type*} [Fintype d] [DecidableEq d]
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (0 : HermitianMat d ℂ).cfc f = 0 := by
  apply HermitianMat.ext
  have h0 : (0 : HermitianMat d ℂ).mat =
      (1 : 𝐔[d]).val * Matrix.diagonal (fun _ : d => ((0 : ℝ) : ℂ)) * (1 : 𝐔[d]).valᴴ := by
    simp
  rw [HermitianMat.cfc_eq_of_eigenvector_basis 0 f 1 (fun _ => 0) h0]
  simp [hf0]

private theorem smul_ker_le_iff {d : Type*} [Fintype d] [DecidableEq d]
    (p q : Prob) (ρ σ : MState d) :
    ((q : ℝ) • σ.M).ker ≤ ((p : ℝ) • ρ.M).ker ↔
      (p : ℝ) = 0 ∨ (0 < (q : ℝ) ∧ σ.M.ker ≤ ρ.M.ker) := by
  have hker_smul : ∀ (r : ℝ) (A : HermitianMat d ℂ), r ≠ 0 → (r • A).ker = A.ker := by
    intro r A hr
    ext v
    simp only [HermitianMat.mem_ker_iff_mulVec_zero, HermitianMat.mat_smul,
      Matrix.smul_mulVec, smul_eq_zero, Complex.ofReal_eq_zero, hr, false_or]
  have hker_zero : (0 : HermitianMat d ℂ).ker = ⊤ := by
    ext v
    simp [HermitianMat.mem_ker_iff_mulVec_zero]
  by_cases hp : (p : ℝ) = 0
  · simp [hp, hker_zero]
  · simp only [hp, false_or]
    rw [hker_smul (p : ℝ) ρ.M hp]
    by_cases hq : (q : ℝ) = 0
    · simp only [hq, lt_irrefl, false_and, iff_false, zero_smul, hker_zero]
      intro htop
      have hzero : ρ.M = 0 := by
        apply HermitianMat.ext
        ext i j
        have hv : WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) ∈ ρ.M.ker :=
          htop trivial
        have hmv := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp hv
        have hi := congrFun hmv i
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hi
      have htr := ρ.tr
      rw [hzero, HermitianMat.trace_zero] at htr
      norm_num at htr
    · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1 (Ne.symm hq)
      rw [hker_smul (q : ℝ) σ.M hq]
      simp [hq_pos]

private theorem inner_smul_log_sub {d : Type*} [Fintype d] [DecidableEq d]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    ⟪p • ρ.M, (p • ρ.M).log - (q • σ.M).log⟫ =
      p * (Real.log p - Real.log q) + p * ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  have hlog_smul : ∀ (r : ℝ) (hr : 0 < r) (τ : MState d),
      (r • τ.M).log = Real.log r • τ.M.supportProj + τ.M.log := by
    intro r hr τ
    rw [HermitianMat.log, HermitianMat.log, cfc_smul, HermitianMat.supportProj_eq_cfc]
    apply HermitianMat.ext
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.cfc_mat_eq,
      HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases hev : τ.M.H.eigenvalues i = 0
      · simp [hev]
      · simp only [hev, ↓reduceIte, Complex.ofReal_one, mul_one, ← Complex.ofReal_add]
        exact congrArg Complex.ofReal (Real.log_mul hr.ne' hev)
    · simp [hij]
  rw [hlog_smul p hp ρ, hlog_smul q hq σ]
  have hsub : (Real.log p • ρ.M.supportProj + ρ.M.log) - (Real.log q • σ.M.supportProj + σ.M.log) =
      (Real.log p • ρ.M.supportProj - Real.log q • σ.M.supportProj) + (ρ.M.log - σ.M.log) := by
    abel
  rw [hsub, HermitianMat.inner_smul_left, HermitianMat.inner_add_right,
    HermitianMat.inner_sub_left, HermitianMat.inner_smul_right, HermitianMat.inner_smul_right,
    HermitianMat.inner_supportProj_self ρ.M, HermitianMat.inner_supportProj_of_ker_le hker,
    ρ.tr, mul_one, mul_one]
  ring

private theorem qRelativeEnt_blockDiag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (ρ σ : MState (Σ k : ι, F k))
    (p q : ProbDistribution ι)
    (ρs σs : ∀ k : ι, MState (F k))
    (hρ : ρ.M = blockDiagHerm (fun k => (p k : ℝ) • (ρs k).M))
    (hσ : σ.M = blockDiagHerm (fun k => (q k : ℝ) • (σs k).M)) :
    qRelativeEnt ρ σ =
      qRelativeEnt (MState.ofClassical p) (MState.ofClassical q) +
        ∑ k : ι, ENNReal.ofReal (p k : ℝ) * qRelativeEnt (ρs k) (σs k) := by
  have hker_eq : σ.M.ker ≤ ρ.M.ker ↔
      ∀ k : ι, (p k : ℝ) = 0 ∨ (0 < (q k : ℝ) ∧ (σs k).M.ker ≤ (ρs k).M.ker) := by
    rw [hρ, hσ, blockDiagHerm_ker_le_iff]
    refine forall_congr' fun k => smul_ker_le_iff (p k) (q k) (ρs k) (σs k)
  have hcl : ((MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker ↔
        ∀ k : ι, (q k : ℝ) = 0 → (p k : ℝ) = 0) ∧
      (⟪(MState.ofClassical p).M,
          (MState.ofClassical p).M.log - (MState.ofClassical q).M.log⟫ =
        ∑ k : ι, (p k : ℝ) * (Real.log (p k : ℝ) - Real.log (q k : ℝ))) := by
    constructor
    · constructor
      · intro hker k hqk
        have hvk : WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) ∈
            (MState.ofClassical q).M.ker := by
          rw [HermitianMat.mem_ker_iff_mulVec_zero]
          ext i
          change (Matrix.diagonal (fun x : ι => ((q x : ℝ) : ℂ))).mulVec
              (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) i = 0
          simp only [Matrix.mulVec_diagonal, Pi.single_apply]
          by_cases hik : i = k
          · subst hik; simp [hqk]
          · simp [hik]
        have hvp := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (hker hvk)
        have hk := congrFun hvp k
        change (Matrix.diagonal (fun x : ι => ((p x : ℝ) : ℂ))).mulVec
            (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) k = 0 at hk
        simp only [Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one, Complex.ofReal_eq_zero] at hk
        exact hk
      · intro hsupp v hv
        rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
        ext k
        have hk := congrFun hv k
        simp only [MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.mulVec_diagonal,
          Pi.zero_apply] at hk ⊢
        rcases mul_eq_zero.mp hk with hq0 | hv0
        · have hqk : (q k : ℝ) = 0 := Complex.ofReal_eq_zero.mp hq0
          simp [hsupp k hqk]
        · simp [hv0]
    · rw [MState.coe_ofClassical, MState.coe_ofClassical, HermitianMat.log, HermitianMat.log,
        HermitianMat.cfc_diagonal, HermitianMat.cfc_diagonal, HermitianMat.inner_sub_left,
        HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [HermitianMat.diagonal_mat, Matrix.diagonal_mul_diagonal, Matrix.trace,
        Matrix.diag, Matrix.diagonal_apply_eq, Function.comp_apply, Complex.re_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.sum_sub_distrib, mul_sub]
  unfold qRelativeEnt
  classical
  by_cases hker : σ.M.ker ≤ ρ.M.ker
  · have hall := hker_eq.mp hker
    have hcl_ker : (MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker := by
      rw [hcl.1]
      intro k hqk
      rcases hall k with hp0 | ⟨hqpos, _⟩
      · exact hp0
      · linarith
    simp only [hker, hcl_ker, ↓reduceIte]
    have hinner_eq : ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
        ⟪(MState.ofClassical p).M, (MState.ofClassical p).M.log - (MState.ofClassical q).M.log⟫ +
          ∑ k : ι, (p k : ℝ) *
            if (σs k).M.ker ≤ (ρs k).M.ker then ⟪(ρs k).M, (ρs k).M.log - (σs k).M.log⟫ else 0 := by
      rw [hρ, hσ, HermitianMat.log, HermitianMat.log, blockDiagHerm_cfc, blockDiagHerm_cfc,
        HermitianMat.inner_sub_left, blockDiagHerm_inner, blockDiagHerm_inner,
        ← Finset.sum_sub_distrib, hcl.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← HermitianMat.inner_sub_left]
      by_cases hp0 : (p k : ℝ) = 0
      · simp [hp0]
      · have hppos : 0 < (p k : ℝ) := lt_of_le_of_ne (p k).property.1 (Ne.symm hp0)
        rcases hall k with hp0' | ⟨hqpos, hk_le⟩
        · exact absurd hp0' hp0
        · simp only [hk_le, ↓reduceIte]
          exact inner_smul_log_sub hppos hqpos (ρs k) (σs k) hk_le
    rw [hinner_eq]
    have hcl_nn : 0 ≤ ⟪(MState.ofClassical p).M,
        (MState.ofClassical p).M.log - (MState.ofClassical q).M.log⟫ :=
      relative_inner_nonneg (MState.ofClassical p) (MState.ofClassical q) hcl_ker
    have hterm_nn : ∀ k ∈ Finset.univ, 0 ≤ (p k : ℝ) *
        if (σs k).M.ker ≤ (ρs k).M.ker then ⟪(ρs k).M, (ρs k).M.log - (σs k).M.log⟫ else 0 := by
      intro k _
      refine mul_nonneg (p k).property.1 ?_
      split_ifs with hk
      · exact relative_inner_nonneg (ρs k) (σs k) hk
      · exact le_rfl
    rw [ENNReal.ofReal_add hcl_nn (Finset.sum_nonneg hterm_nn),
      ENNReal.ofReal_sum_of_nonneg hterm_nn]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp0 : (p k : ℝ) = 0
    · simp [hp0]
    · rcases hall k with hp0' | ⟨_, hk_le⟩
      · exact absurd hp0' hp0
      · simp only [hk_le, ↓reduceIte]
        exact ENNReal.ofReal_mul (p k).property.1
  · simp only [hker, ↓reduceIte]
    rw [hker_eq] at hker
    push Not at hker
    rcases hker with ⟨k₀, hp0, hk0⟩
    have hppos : 0 < (p k₀ : ℝ) := lt_of_le_of_ne (p k₀).property.1 (Ne.symm hp0)
    by_cases hq0 : (q k₀ : ℝ) = 0
    · have hnot_cl : ¬ (MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker := by
        rw [hcl.1]
        intro hall
        exact hp0 (hall k₀ hq0)
      simp [hnot_cl]
    · have hqpos : 0 < (q k₀ : ℝ) := lt_of_le_of_ne (q k₀).property.1 (Ne.symm hq0)
      have hnot_k0 : ¬ (σs k₀).M.ker ≤ (ρs k₀).M.ker := hk0 hqpos
      have hterm_top : ENNReal.ofReal (p k₀ : ℝ) *
          (if (σs k₀).M.ker ≤ (ρs k₀).M.ker then
            ENNReal.ofReal ⟪(ρs k₀).M, (ρs k₀).M.log - (σs k₀).M.log⟫ else ⊤) = ⊤ := by
        simp only [hnot_k0, ↓reduceIte]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hppos).ne'
      have hsum_top : (∑ k : ι, ENNReal.ofReal (p k : ℝ) *
          if (σs k).M.ker ≤ (ρs k).M.ker then
            ENNReal.ofReal ⟪(ρs k).M, (ρs k).M.log - (σs k).M.log⟫ else ⊤) = ⊤ := by
        rw [← top_le_iff]
        calc (⊤ : ENNReal) = ENNReal.ofReal (p k₀ : ℝ) *
              (if (σs k₀).M.ker ≤ (ρs k₀).M.ker then
                ENNReal.ofReal ⟪(ρs k₀).M, (ρs k₀).M.log - (σs k₀).M.log⟫ else ⊤) := hterm_top.symm
          _ ≤ _ := Finset.single_le_sum (f := fun k => ENNReal.ofReal (p k : ℝ) *
              if (σs k).M.ker ≤ (ρs k).M.ker then
                ENNReal.ofReal ⟪(ρs k).M, (ρs k).M.log - (σs k).M.log⟫ else ⊤)
              (fun _ _ => bot_le) (Finset.mem_univ k₀)
      rw [hsum_top, add_top]

private theorem sectorBlockIn_eq_zero_of_prob_zero (ρ : MState (CodeIdx BulkIn BulkOut))
    {α : Sector} (hp0 : (sectorProb ρ α : ℝ) = 0) :
    sectorBlockIn ρ α = 0 := by
  have hpsd := sectorBlockIn_posSemidef ρ α
  have htr : (sectorBlockIn ρ α).trace.re = 0 := (sectorBlockIn_trace ρ α).trans hp0
  let B : HermitianMat (BulkIn α) ℂ := ⟨sectorBlockIn ρ α, hpsd.isHermitian⟩
  have hBnn : 0 ≤ B := HermitianMat.zero_le_iff.mpr hpsd
  have hev0 : ∀ i : BulkIn α, B.H.eigenvalues i = 0 := by
    have hsum : ∑ i : BulkIn α, B.H.eigenvalues i = 0 := by
      rw [HermitianMat.sum_eigenvalues_eq_trace]
      exact htr
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      (HermitianMat.zero_le_iff.mp hBnn).eigenvalues_nonneg j).mp hsum i (Finset.mem_univ i)
  have hspec : B.mat = B.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (B.H.eigenvalues i : ℂ)) * B.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      B.H.spectral_theorem
  change B.mat = 0
  rw [hspec]
  simp [hev0]

private theorem sectorBlockOut_eq_zero_of_prob_zero (ρ : MState (CodeIdx BulkIn BulkOut))
    {α : Sector} (hp0 : (sectorProb ρ α : ℝ) = 0) :
    sectorBlockOut ρ α = 0 := by
  have hpsd := sectorBlockOut_posSemidef ρ α
  have htr : (sectorBlockOut ρ α).trace.re = 0 := (sectorBlockOut_trace ρ α).trans hp0
  let B : HermitianMat (BulkOut α) ℂ := ⟨sectorBlockOut ρ α, hpsd.isHermitian⟩
  have hBnn : 0 ≤ B := HermitianMat.zero_le_iff.mpr hpsd
  have hev0 : ∀ j : BulkOut α, B.H.eigenvalues j = 0 := by
    have hsum : ∑ j : BulkOut α, B.H.eigenvalues j = 0 := by
      rw [HermitianMat.sum_eigenvalues_eq_trace]
      exact htr
    exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      (HermitianMat.zero_le_iff.mp hBnn).eigenvalues_nonneg k).mp hsum j (Finset.mem_univ j)
  have hspec : B.mat = B.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun j => (B.H.eigenvalues j : ℂ)) * B.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      B.H.spectral_theorem
  change B.mat = 0
  rw [hspec]
  simp [hev0]

private theorem algStateIn_eq_blockDiag [∀ α, Nonempty (BulkIn α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    (algStateIn ρ).M = blockDiagHerm (fun α => (sectorProb ρ α : ℝ) • (sectorStateIn ρ α).M) := by
  apply HermitianMat.ext
  ext ⟨α, i⟩ ⟨β, i'⟩
  by_cases hαβ : α = β
  · subst hαβ
    change sectorBlockIn ρ α i i' =
      blockDiagMat (fun γ => ((sectorProb ρ γ : ℝ) • (sectorStateIn ρ γ).M).mat) ⟨α, i⟩ ⟨α, i'⟩
    rw [blockDiagMat_same, HermitianMat.mat_smul]
    by_cases hp : 0 < (sectorProb ρ α : ℝ)
    · simp only [sectorStateIn, hp, ↓reduceDIte, HermitianMat.mat_mk,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_smul]
    · have hp0 : (sectorProb ρ α : ℝ) = 0 := le_antisymm (not_lt.mp hp) (sectorProb ρ α).property.1
      rw [sectorBlockIn_eq_zero_of_prob_zero ρ hp0, hp0]
      simp
  · change (algMatIn ρ) ⟨α, i⟩ ⟨β, i'⟩ = _
    simp [algMatIn, blockDiagHerm, HermitianMat.mat, blockDiagMat_ne _ hαβ, hαβ]

private theorem algStateOut_eq_blockDiag [∀ α, Nonempty (BulkOut α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    (algStateOut ρ).M = blockDiagHerm (fun α => (sectorProb ρ α : ℝ) • (sectorStateOut ρ α).M) := by
  apply HermitianMat.ext
  ext ⟨α, j⟩ ⟨β, j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    change sectorBlockOut ρ α j j' =
      blockDiagMat (fun γ => ((sectorProb ρ γ : ℝ) • (sectorStateOut ρ γ).M).mat) ⟨α, j⟩ ⟨α, j'⟩
    rw [blockDiagMat_same, HermitianMat.mat_smul]
    by_cases hp : 0 < (sectorProb ρ α : ℝ)
    · simp only [sectorStateOut, hp, ↓reduceDIte, HermitianMat.mat_mk,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_smul]
    · have hp0 : (sectorProb ρ α : ℝ) = 0 := le_antisymm (not_lt.mp hp) (sectorProb ρ α).property.1
      rw [sectorBlockOut_eq_zero_of_prob_zero ρ hp0, hp0]
      simp
  · change (algMatOut ρ) ⟨α, j⟩ ⟨β, j'⟩ = _
    simp [algMatOut, blockDiagHerm, HermitianMat.mat, blockDiagMat_ne _ hαβ, hαβ]

theorem exp_val_centerHerm (ρ : MState (CodeIdx BulkIn BulkOut)) (c : Sector → ℝ) :
    ρ.exp_val (centerHerm c) = ∑ α : Sector, (sectorProb ρ α : ℝ) * c α := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  simp only [centerHerm, HermitianMat.diagonal_mat, Matrix.mul_diagonal, Matrix.trace, Matrix.diag,
    Fintype.sum_sigma, Complex.re_sum, sectorProb, ProbDistribution.mk'_coe]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem algebraicEntropyIn_eq_shannon_add_avg [∀ α, Nonempty (BulkIn α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Sᵥₙ (algStateIn ρ) =
      Hₛ (sectorProb ρ) + ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α) := by
  rw [Sᵥₙ_eq_trace_cfc, algStateIn_eq_blockDiag ρ, blockDiagHerm_cfc, blockDiagHerm_trace]
  simp_rw [trace_cfc_negMulLog_smul]
  rw [Finset.sum_add_distrib]
  rfl

theorem algebraicEntropyOut_eq_shannon_add_avg [∀ α, Nonempty (BulkOut α)]
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    Sᵥₙ (algStateOut ρ) =
      Hₛ (sectorProb ρ) + ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateOut ρ α) := by
  rw [Sᵥₙ_eq_trace_cfc, algStateOut_eq_blockDiag ρ, blockDiagHerm_cfc, blockDiagHerm_trace]
  simp_rw [trace_cfc_negMulLog_smul]
  rw [Finset.sum_add_distrib]
  rfl

theorem algebraicRelativeEntIn_eq_classical_add_avg [∀ α, Nonempty (BulkIn α)]
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) :
    qRelativeEnt (algStateIn ρ) (algStateIn σ) =
      qRelativeEnt (MState.ofClassical (sectorProb ρ)) (MState.ofClassical (sectorProb σ)) +
        ∑ α : Sector,
          ENNReal.ofReal (sectorProb ρ α : ℝ) *
            qRelativeEnt (sectorStateIn ρ α) (sectorStateIn σ α) :=
  qRelativeEnt_blockDiag_eq (algStateIn ρ) (algStateIn σ) (sectorProb ρ) (sectorProb σ)
    (sectorStateIn ρ) (sectorStateIn σ) (algStateIn_eq_blockDiag ρ) (algStateIn_eq_blockDiag σ)

theorem algebraicRelativeEntOut_eq_classical_add_avg [∀ α, Nonempty (BulkOut α)]
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) :
    qRelativeEnt (algStateOut ρ) (algStateOut σ) =
      qRelativeEnt (MState.ofClassical (sectorProb ρ)) (MState.ofClassical (sectorProb σ)) +
        ∑ α : Sector,
          ENNReal.ofReal (sectorProb ρ α : ℝ) *
            qRelativeEnt (sectorStateOut ρ α) (sectorStateOut σ α) :=
  qRelativeEnt_blockDiag_eq (algStateOut ρ) (algStateOut σ) (sectorProb ρ) (sectorProb σ)
    (sectorStateOut ρ) (sectorStateOut σ) (algStateOut_eq_blockDiag ρ) (algStateOut_eq_blockDiag σ)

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

private theorem embedIn_conjTranspose {Sector : Type*} [DecidableEq Sector]
    {BulkIn BulkOut : Sector → Type*} [∀ α, DecidableEq (BulkOut α)]
    (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) :
    (embedIn (BulkOut := BulkOut) f)ᴴ = embedIn (fun α => (f α)ᴴ) := by
  funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.conjTranspose_apply, embedIn, ↓reduceDIte]
    by_cases hjj' : j = j'
    · subst hjj'; simp
    · simp [hjj', Ne.symm hjj']
  · simp [Matrix.conjTranspose_apply, embedIn, hαβ, Ne.symm hαβ]

private theorem embedIn_add {Sector : Type*} [DecidableEq Sector]
    {BulkIn BulkOut : Sector → Type*} [∀ α, DecidableEq (BulkOut α)]
    (f₁ f₂ : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) :
    embedIn (BulkOut := BulkOut) (fun α => f₁ α + f₂ α) = embedIn f₁ + embedIn f₂ := by
  funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.add_apply, embedIn, ↓reduceDIte]
    by_cases hjj' : j = j' <;> simp [hjj']
  · simp [Matrix.add_apply, embedIn, hαβ]

private theorem embedIn_smul {Sector : Type*} [DecidableEq Sector]
    {BulkIn BulkOut : Sector → Type*} [∀ α, DecidableEq (BulkOut α)]
    (z : ℂ) (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) :
    embedIn (BulkOut := BulkOut) (fun α => z • f α) = z • embedIn f := by
  funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.smul_apply, smul_eq_mul, embedIn, ↓reduceDIte]
    by_cases hjj' : j = j' <;> simp [hjj']
  · simp [Matrix.smul_apply, embedIn, hαβ]

private theorem embedIn_one {Sector : Type*} [DecidableEq Sector]
    {BulkIn BulkOut : Sector → Type*} [∀ α, DecidableEq (BulkIn α)] [∀ α, DecidableEq (BulkOut α)] :
    embedIn (BulkOut := BulkOut) (fun α => (1 : Matrix (BulkIn α) (BulkIn α) ℂ)) = 1 := by
  funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp only [embedIn, ↓reduceDIte, Matrix.one_apply, Sigma.mk.inj_iff, Prod.mk.injEq,
      heq_eq_eq, true_and]
    by_cases hii' : i = i' <;> by_cases hjj' : j = j' <;> simp [hii', hjj']
  · have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨β, (i', j')⟩ :=
      fun h => hαβ (congrArg Sigma.fst h)
    simp [embedIn, hαβ, Matrix.one_apply_ne hne]

private theorem embedIn_mul {Sector : Type*} [Fintype Sector] [DecidableEq Sector]
    {BulkIn BulkOut : Sector → Type*}
    [∀ α, Fintype (BulkIn α)] [∀ α, Fintype (BulkOut α)] [∀ α, DecidableEq (BulkOut α)]
    (f₁ f₂ : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ) :
    embedIn (BulkOut := BulkOut) f₁ * embedIn f₂ = embedIn (fun α => f₁ α * f₂ α) := by
  funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [embedIn, ↓reduceDIte]
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceDIte, ite_mul, zero_mul, mul_ite, mul_zero]
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [↓reduceIte, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hjj', ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases hjl : j = l
        · subst hjl; simp [hjj']
        · simp [hjl]
    · intro γ _ hγα
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [Ne.symm hγα]
    · intro h; exact absurd (Finset.mem_univ α) h
  · simp only [embedIn, hαβ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [hαβ]
    · simp [hαγ]

private theorem of_unitaries_in_bulkAlgebra
    {P : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ → Prop}
    (hadd : ∀ X Y, P X → P Y → P (X + Y))
    (hsmul : ∀ (z : ℂ) X, P X → P (z • X))
    (hunitary : ∀ U : 𝐔[CodeIdx BulkIn BulkOut], IsInBulkAlgebra U.val → P U.val) :
    ∀ O, IsInBulkAlgebra O → P O := by
  have hzero : P 0 := by
    have h1 : P (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :=
      hunitary 1 ⟨fun _ => 1, embedIn_one.symm⟩
    simpa using hsmul 0 1 h1
  have hproj : ∀ Q : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ,
      IsInBulkAlgebra Q → Qᴴ = Q → Q * Q = Q → P Q := by
    intro Q hQ hQh hQsq
    have h1 : P (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ) :=
      hunitary 1 ⟨fun _ => 1, embedIn_one.symm⟩
    let W : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ := 1 - (2 : ℂ) • Q
    have hWh : Wᴴ = W := by
      simp [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hQh]
    have hWmem : W ∈ 𝐔[CodeIdx BulkIn BulkOut] := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hWh]
      simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hQsq]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hWalg : IsInBulkAlgebra W := by
      rcases hQ with ⟨f, rfl⟩
      refine ⟨fun α => 1 - (2 : ℂ) • f α, ?_⟩
      simp only [W, sub_eq_add_neg, ← neg_smul]
      rw [embedIn_add, embedIn_one, embedIn_smul]
    have hPW : P W := hunitary ⟨W, hWmem⟩ hWalg
    have hQeq : Q = (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + (-1 : ℂ) • W) := by
      ext x y
      simp only [W, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    rw [hQeq]
    exact hsmul _ _ (hadd _ _ h1 (hsmul _ _ hPW))
  have hherm : ∀ f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ,
      (∀ α, (f α).IsHermitian) → P (embedIn (BulkOut := BulkOut) f) := by
    intro f hf
    let Q : (Σ α : Sector, BulkIn α) →
        Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ := fun p =>
      embedIn fun γ =>
        if h : γ = p.1 then
          h ▸ Matrix.vecMulVec ((hf p.1).eigenvectorBasis p.2).ofLp
                (star ((hf p.1).eigenvectorBasis p.2).ofLp)
        else 0
    have hQ_P : ∀ p : Σ α : Sector, BulkIn α, P (Q p) := fun ⟨α, k⟩ => by
      refine hproj (Q ⟨α, k⟩) ⟨_, rfl⟩ ?_ ?_
      · rw [embedIn_conjTranspose]
        congr 1
        funext γ
        by_cases hγα : γ = α
        · subst hγα
          simp only [↓reduceDIte]
          exact (Matrix.PosSemidef.outer_self_conj ((hf γ).eigenvectorBasis k).ofLp).isHermitian.eq
        · simp [hγα]
      · rw [embedIn_mul]
        congr 1
        funext γ
        by_cases hγα : γ = α
        · subst hγα
          simp only [↓reduceDIte]
          ext a b
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
          have hnorm : ∑ x : BulkIn γ,
              star (((hf γ).eigenvectorBasis k).ofLp x) *
                ((hf γ).eigenvectorBasis k).ofLp x = 1 := by
            have h1 := (hf γ).eigenvectorBasis.orthonormal.1 k
            have hsq : ∑ x : BulkIn γ, ‖((hf γ).eigenvectorBasis k).ofLp x‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, h1]; norm_num
            have hterm : ∀ x : BulkIn γ,
                star (((hf γ).eigenvectorBasis k).ofLp x) *
                  ((hf γ).eigenvectorBasis k).ofLp x =
                ((‖((hf γ).eigenvectorBasis k).ofLp x‖ ^ 2 : ℝ) : ℂ) := fun x => by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            simp_rw [hterm]
            exact_mod_cast hsq
          calc
            ∑ x : BulkIn γ,
                ((hf γ).eigenvectorBasis k).ofLp a * star (((hf γ).eigenvectorBasis k).ofLp x) *
                  (((hf γ).eigenvectorBasis k).ofLp x * star (((hf γ).eigenvectorBasis k).ofLp b))
              = ((hf γ).eigenvectorBasis k).ofLp a *
                  (∑ x : BulkIn γ, star (((hf γ).eigenvectorBasis k).ofLp x) *
                    ((hf γ).eigenvectorBasis k).ofLp x) *
                  star (((hf γ).eigenvectorBasis k).ofLp b) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => by ring
            _ = ((hf γ).eigenvectorBasis k).ofLp a * star (((hf γ).eigenvectorBasis k).ofLp b) := by
                rw [hnorm, mul_one]
        · simp [hγα]
    have hsum_eq : embedIn (BulkOut := BulkOut) f =
        ∑ p : Σ α : Sector, BulkIn α, (((hf p.1).eigenvalues p.2 : ℝ) : ℂ) • Q p := by
      funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
      rw [Matrix.sum_apply, Fintype.sum_sigma]
      by_cases hαβ : α = β
      · subst hαβ
        rw [Finset.sum_eq_single α]
        · simp only [embedIn, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Q]
          by_cases hjj' : j = j'
          · subst hjj'
            simp only [↓reduceIte, Matrix.vecMulVec_apply, Pi.star_apply]
            have hspec : f α = (hf α).eigenvectorUnitary.val *
                Matrix.diagonal (fun k => ((hf α).eigenvalues k : ℂ)) *
                (hf α).eigenvectorUnitary.valᴴ := by
              simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
                Function.comp_def] using (hf α).spectral_theorem
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
              Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_congr rfl fun k _ => by ring
          · simp [hjj']
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => by
            simp [Q, embedIn, Ne.symm hγα]
        · intro h; exact absurd (Finset.mem_univ α) h
      · simp only [embedIn, hαβ, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ => by
          simp [Q, embedIn, hαβ]
    rw [hsum_eq]
    exact Finset.sum_induction _ P hadd hzero fun p _ => hsmul _ _ (hQ_P p)
  rintro O ⟨f, rfl⟩
  let f₁ : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ := fun α => (2⁻¹ : ℂ) • (f α + (f α)ᴴ)
  let f₂ : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ := fun α => (-(2⁻¹ : ℂ) * Complex.I) • (f α - (f α)ᴴ)
  have hf₁ : ∀ α, (f₁ α).IsHermitian := fun α => by
    change (f₁ α)ᴴ = f₁ α
    simp only [f₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, star_inv₀, star_ofNat, add_comm]
  have hf₂ : ∀ α, (f₂ α).IsHermitian := fun α => by
    change (f₂ α)ᴴ = f₂ α
    simp only [f₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_mul', star_neg, star_inv₀, star_ofNat,
      Complex.star_def, Complex.conj_I]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hdecomp : embedIn (BulkOut := BulkOut) f =
      embedIn f₁ + Complex.I • embedIn f₂ := by
    rw [← embedIn_smul, ← embedIn_add]
    congr 1
    funext α
    ext a b
    simp only [f₁, f₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdecomp]
  exact hadd _ _ (hherm f₁ hf₁) (hsmul Complex.I _ (hherm f₂ hf₂))

private theorem unitary_ct_mul {m : Type*} [Fintype m] [DecidableEq m] (U : 𝐔[m]) :
    U.valᴴ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private theorem unitary_mul_ct {m : Type*} [Fintype m] [DecidableEq m] (U : 𝐔[m]) :
    U.val * U.valᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private theorem exists_unitary_mul_eq_of_gram_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] (L R : Matrix m n ℂ) (hG : Lᴴ * L = Rᴴ * R) :
    ∃ U : 𝐔[m], U.val * L = R := by
  let _instFin : Fintype n := Fintype.ofFinite n
  let _instDec : DecidableEq n := Classical.decEq n
  let fL : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := Matrix.toEuclideanLin L
  let fR : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := Matrix.toEuclideanLin R
  have hfL : ∀ x, (fL x).ofLp = L.mulVec x.ofLp := fun _ => rfl
  have hfR : ∀ x, (fR x).ofLp = R.mulVec x.ofLp := fun _ => rfl
  have hinner : ∀ x y : EuclideanSpace ℂ n, inner ℂ (fR x) (fR y) = inner ℂ (fL x) (fL y) := by
    intro x y
    have hE : ∀ (M : Matrix m n ℂ),
        inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y) =
          star x.ofLp ⬝ᵥ (Mᴴ * M).mulVec y.ofLp := fun M => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (M.mulVec x.ofLp) ⬝ᵥ M.mulVec y.ofLp = _
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [hE R, hE L, hG]
  let K₁ : Submodule ℂ (EuclideanSpace ℂ m) := LinearMap.range fL
  let K₂ : Submodule ℂ (EuclideanSpace ℂ m) := LinearMap.range fR
  let b₁ := stdOrthonormalBasis ℂ K₁
  let b₁p := stdOrthonormalBasis ℂ K₁ᗮ
  let b₂p := stdOrthonormalBasis ℂ K₂ᗮ
  let xs : Fin (Module.finrank ℂ K₁) → EuclideanSpace ℂ n :=
    fun i => (b₁ i).property.choose
  have hxs : ∀ i, fL (xs i) = (b₁ i : EuclideanSpace ℂ m) :=
    fun i => (b₁ i).property.choose_spec
  let w : Fin (Module.finrank ℂ K₁) → EuclideanSpace ℂ m := fun i => fR (xs i)
  have hw_mem : ∀ i, w i ∈ K₂ := fun i => ⟨xs i, rfl⟩
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner (xs i) (xs j), hxs i, hxs j]
    exact (orthonormal_iff_ite.mp b₁.orthonormal) i j
  have hfR_expand : ∀ x : EuclideanSpace ℂ n,
      fR x = ∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) (fL x) • w i := by
    intro x
    let z : EuclideanSpace ℂ n := ∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) (fL x) • xs i
    have hLz : fL z = fL x := by
      simp only [z, map_sum, map_smul, hxs]
      have hrepr := congrArg Subtype.val (b₁.sum_repr ⟨fL x, ⟨x, rfl⟩⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
        OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using hrepr
    have hdiff : fR (x - z) = 0 := by
      have h0 : inner ℂ (fR (x - z)) (fR (x - z)) = 0 := by
        rw [hinner, map_sub, hLz, sub_self, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    have hRz : fR x = fR z := sub_eq_zero.mp (by rwa [map_sub] at hdiff)
    rw [hRz]
    simp only [z, map_sum, map_smul, w]
  have hrank : Module.finrank ℂ K₁ = Module.finrank ℂ K₂ := by
    apply le_antisymm
    · let wSub : Fin (Module.finrank ℂ K₁) → K₂ := fun i => ⟨w i, hw_mem i⟩
      have hli : LinearIndependent ℂ wSub := by
        have hli' := hw_orth.linearIndependent
        refine LinearIndependent.of_comp K₂.subtype ?_
        simpa [Function.comp_def, wSub] using hli'
      have hle := hli.fintype_card_le_finrank
      simpa using hle
    · let wSub : Fin (Module.finrank ℂ K₁) → K₂ := fun i => ⟨w i, hw_mem i⟩
      have hspan : Submodule.span ℂ (Set.range wSub) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, ⟨x, rfl⟩⟩ _
        have hy : (⟨fR x, ⟨x, rfl⟩⟩ : K₂) =
            ∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) (fL x) • wSub i := by
          apply Subtype.ext
          simpa [wSub] using hfR_expand x
        rw [hy]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hle := finrank_span_le_card (R := ℂ) (Set.range wSub)
      rw [hspan, finrank_top] at hle
      have hcard : (Set.range wSub).toFinset.card ≤ Module.finrank ℂ K₁ := by
        calc (Set.range wSub).toFinset.card
            = (Finset.univ.image wSub).card := by
                congr 1
                ext y
                simp
          _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ K₁))).card := Finset.card_image_le
          _ = Module.finrank ℂ K₁ := by simp
      exact hle.trans hcard
  have hrankp : Module.finrank ℂ K₁ᗮ = Module.finrank ℂ K₂ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal K₁
    have h2 := Submodule.finrank_add_finrank_orthogonal K₂
    omega
  let e : Fin (Module.finrank ℂ K₁ᗮ) ≃ Fin (Module.finrank ℂ K₂ᗮ) :=
    (Fin.castOrderIso hrankp).toEquiv
  let U : Matrix m m ℂ := fun a b =>
    (∑ i, (w i).ofLp a * star ((b₁ i : EuclideanSpace ℂ m).ofLp b)) +
    (∑ j, ((b₂p (e j) : EuclideanSpace ℂ m).ofLp a) * star ((b₁p j : EuclideanSpace ℂ m).ofLp b))
  have hU_mulVec : ∀ v : EuclideanSpace ℂ m,
      WithLp.toLp 2 (U.mulVec v.ofLp) =
        (∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) v • w i) +
        (∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) v • (b₂p (e j) : EuclideanSpace ℂ m)) := by
    intro v
    have hof_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (g : ι → EuclideanSpace ℂ m) (a : m),
        (∑ i ∈ s, g i).ofLp a = ∑ i ∈ s, (g i).ofLp a := by
      intro ι _ s g a
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    apply WithLp.ofLp_injective 2
    ext a
    change (U.mulVec v.ofLp) a =
      ((∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) v • w i) +
        (∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) v • (b₂p (e j) : EuclideanSpace ℂ m))).ofLp a
    rw [WithLp.ofLp_add, Pi.add_apply, hof_sum, hof_sum]
    simp only [Matrix.mulVec, dotProduct, U, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b i => (w i).ofLp a * star ((b₁ i : EuclideanSpace ℂ m).ofLp b) * v.ofLp b),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b j => ((b₂p (e j) : EuclideanSpace ℂ m).ofLp a) *
        star ((b₁p j : EuclideanSpace ℂ m).ofLp b) * v.ofLp b)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hU_inner : ∀ u v : EuclideanSpace ℂ m,
      inner ℂ (WithLp.toLp 2 (U.mulVec u.ofLp)) (WithLp.toLp 2 (U.mulVec v.ofLp)) =
        inner ℂ u v := by
    intro u v
    rw [hU_mulVec u, hU_mulVec v]
    have hcross1 : ∀ i j, inner ℂ (w i) (b₂p (e j) : EuclideanSpace ℂ m) = 0 := fun i j =>
      (Submodule.mem_orthogonal K₂ _).mp (b₂p (e j)).property (w i) (hw_mem i)
    have hcross2 : ∀ j i, inner ℂ (b₂p (e j) : EuclideanSpace ℂ m) (w i) = 0 := fun j i => by
      rw [← inner_conj_symm, hcross1 i j, map_zero]
    have h11 : inner ℂ (∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) u • w i)
        (∑ i', inner ℂ (b₁ i' : EuclideanSpace ℂ m) v • w i') =
        ∑ i, star (inner ℂ (b₁ i : EuclideanSpace ℂ m) u) *
          inner ℂ (b₁ i : EuclideanSpace ℂ m) v := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hw_orth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h22 : inner ℂ
        (∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) u • (b₂p (e j) : EuclideanSpace ℂ m))
        (∑ j', inner ℂ (b₁p j' : EuclideanSpace ℂ m) v • (b₂p (e j') : EuclideanSpace ℂ m)) =
        ∑ j, star (inner ℂ (b₁p j : EuclideanSpace ℂ m) u) *
          inner ℂ (b₁p j : EuclideanSpace ℂ m) v := by
      have horth2 : ∀ j j', inner ℂ (b₂p (e j) : EuclideanSpace ℂ m)
          (b₂p (e j') : EuclideanSpace ℂ m) = if j = j' then 1 else 0 := fun j j' => by
        have h := (orthonormal_iff_ite.mp b₂p.orthonormal) (e j) (e j')
        simpa [e.injective.eq_iff] using h
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth2,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h12 : inner ℂ (∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) u • w i)
        (∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) v • (b₂p (e j) : EuclideanSpace ℂ m)) = 0 := by
      simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hcross1]
    have h21 : inner ℂ
        (∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) u • (b₂p (e j) : EuclideanSpace ℂ m))
        (∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) v • w i) = 0 := by
      simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hcross2]
    rw [inner_add_left, inner_add_right, inner_add_right, h11, h12, h21, h22, add_zero, zero_add]
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := K₁.exists_add_mem_mem_orthogonal u
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := K₁.exists_add_mem_mem_orthogonal v
    have hiu : ∀ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) (u₁ + u₂) =
        inner ℂ (b₁ i : EuclideanSpace ℂ m) u₁ := fun i => by
      rw [inner_add_right, (Submodule.mem_orthogonal K₁ _).mp hu₂ _ (b₁ i).property, add_zero]
    have hiv : ∀ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) (v₁ + v₂) =
        inner ℂ (b₁ i : EuclideanSpace ℂ m) v₁ := fun i => by
      rw [inner_add_right, (Submodule.mem_orthogonal K₁ _).mp hv₂ _ (b₁ i).property, add_zero]
    have hju : ∀ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) (u₁ + u₂) =
        inner ℂ (b₁p j : EuclideanSpace ℂ m) u₂ := fun j => by
      rw [inner_add_right, ← inner_conj_symm,
        (Submodule.mem_orthogonal K₁ _).mp (b₁p j).property u₁ hu₁, map_zero, zero_add]
    have hjv : ∀ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) (v₁ + v₂) =
        inner ℂ (b₁p j : EuclideanSpace ℂ m) v₂ := fun j => by
      rw [inner_add_right, ← inner_conj_symm,
        (Submodule.mem_orthogonal K₁ _).mp (b₁p j).property v₁ hv₁, map_zero, zero_add]
    simp_rw [hiu, hiv, hju, hjv]
    have hp1 : ∑ i, star (inner ℂ (b₁ i : EuclideanSpace ℂ m) u₁) *
        inner ℂ (b₁ i : EuclideanSpace ℂ m) v₁ = inner ℂ u₁ v₁ := by
      have hu1' : u₁ =
          ∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) u₁ • (b₁ i : EuclideanSpace ℂ m) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
          OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using
          (congrArg Subtype.val (b₁.sum_repr ⟨u₁, hu₁⟩)).symm
      have hv1' : v₁ =
          ∑ i, inner ℂ (b₁ i : EuclideanSpace ℂ m) v₁ • (b₁ i : EuclideanSpace ℂ m) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
          OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using
          (congrArg Subtype.val (b₁.sum_repr ⟨v₁, hv₁⟩)).symm
      conv_rhs => rw [hu1', hv1']
      have horth1 : ∀ i j, inner ℂ (b₁ i : EuclideanSpace ℂ m) (b₁ j : EuclideanSpace ℂ m) =
          if i = j then 1 else 0 := fun i j => (orthonormal_iff_ite.mp b₁.orthonormal) i j
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth1,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hp2 : ∑ j, star (inner ℂ (b₁p j : EuclideanSpace ℂ m) u₂) *
        inner ℂ (b₁p j : EuclideanSpace ℂ m) v₂ = inner ℂ u₂ v₂ := by
      have hu2' : u₂ =
          ∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) u₂ • (b₁p j : EuclideanSpace ℂ m) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
          OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using
          (congrArg Subtype.val (b₁p.sum_repr ⟨u₂, hu₂⟩)).symm
      have hv2' : v₂ =
          ∑ j, inner ℂ (b₁p j : EuclideanSpace ℂ m) v₂ • (b₁p j : EuclideanSpace ℂ m) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
          OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using
          (congrArg Subtype.val (b₁p.sum_repr ⟨v₂, hv₂⟩)).symm
      conv_rhs => rw [hu2', hv2']
      have horth1p : ∀ i j, inner ℂ (b₁p i : EuclideanSpace ℂ m) (b₁p j : EuclideanSpace ℂ m) =
          if i = j then 1 else 0 := fun i j => (orthonormal_iff_ite.mp b₁p.orthonormal) i j
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth1p,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hp1, hp2, inner_add_left, inner_add_right, inner_add_right]
    have ho1 : inner ℂ u₁ v₂ = 0 := (Submodule.mem_orthogonal K₁ _).mp hv₂ u₁ hu₁
    have ho2 : inner ℂ u₂ v₁ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal K₁ _).mp hu₂ v₁ hv₁, map_zero]
    rw [ho1, ho2, add_zero, zero_add]
  have hUmem : U ∈ 𝐔[m] := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have h := hU_inner (WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) a 1))
      (WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) b 1))
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Pi.single_apply] at h ⊢
    have hlhs : ∑ x : m, U x b * star (U x a) = ∑ x : m, star (U x a) * U x b :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hrhs : ∑ x : m, (if x = b then (1 : ℂ) else 0) * star (if x = a then (1 : ℂ) else 0) =
        if a = b then 1 else 0 := by
      rw [Finset.sum_eq_single b]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      · intro x _ hxb; simp [hxb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    rw [← hlhs, h, hrhs]
  refine ⟨⟨U, hUmem⟩, ?_⟩
  ext a j
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) j 1)
  have hperp : ∀ k, inner ℂ (b₁p k : EuclideanSpace ℂ m) (fL x) = 0 := fun k => by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal K₁ _).mp (b₁p k).property (fL x) ⟨x, rfl⟩,
      map_zero]
  have hvec := hU_mulVec (fL x)
  simp_rw [hperp, zero_smul, Finset.sum_const_zero, add_zero] at hvec
  rw [← hfR_expand x] at hvec
  have hcomp := congrFun (congrArg WithLp.ofLp hvec) a
  simp only [hfL, hfR, Matrix.mulVec_mulVec] at hcomp
  change ((U * L) *ᵥ Pi.single (M := fun _ => ℂ) j 1) a =
    (R *ᵥ Pi.single (M := fun _ => ℂ) j 1) a at hcomp
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hcomp

private def swapIdxEquiv : CodeIdx BulkOut BulkIn ≃ CodeIdx BulkIn BulkOut where
  toFun c := ⟨c.1, (c.2.2, c.2.1)⟩
  invFun c := ⟨c.1, (c.2.2, c.2.1)⟩
  left_inv c := by rcases c with ⟨α, ⟨j, i⟩⟩; rfl
  right_inv c := by rcases c with ⟨α, ⟨i, j⟩⟩; rfl

private def swapState (ρ : MState (CodeIdx BulkIn BulkOut)) : MState (CodeIdx BulkOut BulkIn) :=
  ρ.relabel swapIdxEquiv

private def swapCode (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    SubalgebraCode Abar A Sector BulkOut BulkIn where
  V x c := C.V (x.2, x.1) (swapIdxEquiv c)
  isometry := by
    ext c₁ c₂
    have hiso := congrFun₂ C.isometry (swapIdxEquiv c₁) (swapIdxEquiv c₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hiso
    change (∑ x : Abar × A, star (C.V (x.2, x.1) (swapIdxEquiv c₁)) *
        C.V (x.2, x.1) (swapIdxEquiv c₂)) = if c₁ = c₂ then 1 else 0
    have hsum : (∑ x : Abar × A, star (C.V (x.2, x.1) (swapIdxEquiv c₁)) *
        C.V (x.2, x.1) (swapIdxEquiv c₂)) =
        ∑ y : A × Abar, star (C.V y (swapIdxEquiv c₁)) * C.V y (swapIdxEquiv c₂) :=
      (Equiv.prodComm Abar A).sum_comp
        (fun y => star (C.V y (swapIdxEquiv c₁)) * C.V y (swapIdxEquiv c₂))
    rw [hsum, hiso]
    simp [swapIdxEquiv.injective.eq_iff]

private theorem swapCode_reconstructsIn_iff (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (swapCode C).ReconstructsIn ↔ C.ReconstructsOut := by
  have hsub : ∀ (g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ) (O_Abar : Matrix Abar Abar ℂ),
      ((O_Abar ⊗ₖ (1 : Matrix A A ℂ)) * (swapCode C).V = (swapCode C).V * embedIn g) ↔
      (((1 : Matrix A A ℂ) ⊗ₖ O_Abar) * C.V = C.V * embedOut g) := by
    intro g O_Abar
    constructor
    · intro h
      ext ⟨a, b⟩ ⟨α, ⟨i, j⟩⟩
      have h1 := congrFun₂ h (b, a) ⟨α, (j, i)⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
        Fintype.sum_sigma] at h1 ⊢
      simp only [swapCode, swapIdxEquiv, Equiv.coe_fn_mk, embedIn, embedOut] at h1 ⊢
      have hL : (∑ a' : A, ∑ b' : Abar,
            (if a = a' then 1 else 0) * O_Abar b b' * C.V (a', b') ⟨α, (i, j)⟩) =
          ∑ b' : Abar, ∑ a' : A,
            O_Abar b b' * (if a = a' then 1 else 0) * C.V (a', b') ⟨α, (i, j)⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => by ring
      have hR : (∑ γ : Sector, ∑ k : BulkIn γ, ∑ l : BulkOut γ,
          C.V (a, b) ⟨γ, (k, l)⟩ *
            if hγ : γ = α then if k = hγ.symm ▸ i then g γ l (hγ.symm ▸ j) else 0 else 0) =
          ∑ γ : Sector, ∑ l : BulkOut γ, ∑ k : BulkIn γ,
            C.V (a, b) ⟨γ, (k, l)⟩ *
              if hγ : γ = α then if k = hγ.symm ▸ i then g γ l (hγ.symm ▸ j) else 0 else 0 := by
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      rw [hL, hR]
      exact h1
    · intro h
      ext ⟨b, a⟩ ⟨α, ⟨j, i⟩⟩
      have h1 := congrFun₂ h (a, b) ⟨α, (i, j)⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
        Fintype.sum_sigma] at h1 ⊢
      simp only [swapCode, swapIdxEquiv, Equiv.coe_fn_mk, embedIn, embedOut] at h1 ⊢
      have hL : (∑ b' : Abar, ∑ a' : A,
            O_Abar b b' * (if a = a' then 1 else 0) * C.V (a', b') ⟨α, (i, j)⟩) =
          ∑ a' : A, ∑ b' : Abar,
            (if a = a' then 1 else 0) * O_Abar b b' * C.V (a', b') ⟨α, (i, j)⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      have hR : (∑ γ : Sector, ∑ l : BulkOut γ, ∑ k : BulkIn γ,
          C.V (a, b) ⟨γ, (k, l)⟩ *
            if hγ : γ = α then if k = hγ.symm ▸ i then g γ l (hγ.symm ▸ j) else 0 else 0) =
          ∑ γ : Sector, ∑ k : BulkIn γ, ∑ l : BulkOut γ,
            C.V (a, b) ⟨γ, (k, l)⟩ *
              if hγ : γ = α then if k = hγ.symm ▸ i then g γ l (hγ.symm ▸ j) else 0 else 0 := by
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      rw [hL, hR]
      exact h1
  have hembedOut_ct : ∀ g : ∀ α, Matrix (BulkOut α) (BulkOut α) ℂ,
      (embedOut (BulkIn := BulkIn) g)ᴴ = embedOut (fun α => (g α)ᴴ) := by
    intro g
    funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [Matrix.conjTranspose_apply, embedOut, ↓reduceDIte]
      by_cases hii' : i = i'
      · subst hii'; simp
      · simp [hii', Ne.symm hii']
    · simp [Matrix.conjTranspose_apply, embedOut, hαβ, Ne.symm hαβ]
  constructor
  · rintro h _ ⟨g, rfl⟩
    obtain ⟨O_Abar, h1, h2⟩ := h (embedIn g) ⟨g, rfl⟩
    refine ⟨O_Abar, (hsub g O_Abar).mp h1, ?_⟩
    rw [hembedOut_ct]
    rw [embedIn_conjTranspose] at h2
    exact (hsub (fun α => (g α)ᴴ) O_Abarᴴ).mp h2
  · rintro h _ ⟨g, rfl⟩
    obtain ⟨O_Abar, h1, h2⟩ := h (embedOut g) ⟨g, rfl⟩
    refine ⟨O_Abar, (hsub g O_Abar).mpr h1, ?_⟩
    rw [embedIn_conjTranspose]
    rw [hembedOut_ct] at h2
    exact (hsub (fun α => (g α)ᴴ) O_Abarᴴ).mpr h2

private theorem swapCode_compressesOut_iff (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (swapCode C).CompressesOutToCommutant ↔ C.CompressesInToAlgebra := by
  have hmat : ∀ (X : Matrix A A ℂ) (f : ∀ α, Matrix (BulkIn α) (BulkIn α) ℂ),
      ((swapCode C).Vᴴ * ((1 : Matrix Abar Abar ℂ) ⊗ₖ X) * (swapCode C).V = embedOut f) ↔
      (C.Vᴴ * (X ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = embedIn f) := by
    intro X f
    have hEntry : ∀ (c₁ c₂ : CodeIdx BulkIn BulkOut),
        ((swapCode C).Vᴴ * ((1 : Matrix Abar Abar ℂ) ⊗ₖ X) * (swapCode C).V)
          (swapIdxEquiv.symm c₁) (swapIdxEquiv.symm c₂) =
        (C.Vᴴ * (X ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V) c₁ c₂ := by
      rintro ⟨α₁, ⟨i₁, j₁⟩⟩ ⟨α₂, ⟨i₂, j₂⟩⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.kronecker_apply, Matrix.one_apply]
      simp only [swapCode, swapIdxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_comm (s := (Finset.univ : Finset Abar)) (t := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      congr 1
      rw [Finset.sum_comm (s := (Finset.univ : Finset Abar)) (t := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases hb : b₁ = b₂ <;> simp [hb, mul_comm]
    constructor
    · intro h
      funext ⟨α, ⟨i₁, j₁⟩⟩ ⟨β, ⟨i₂, j₂⟩⟩
      rw [← hEntry ⟨α, (i₁, j₁)⟩ ⟨β, (i₂, j₂)⟩, h]
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hj : j₁ = j₂ <;> simp [swapIdxEquiv, embedOut, embedIn, hj]
      · simp [swapIdxEquiv, embedOut, embedIn, hαβ]
    · intro h
      funext ⟨α, ⟨j₁, i₁⟩⟩ ⟨β, ⟨j₂, i₂⟩⟩
      have he := hEntry ⟨α, (i₁, j₁)⟩ ⟨β, (i₂, j₂)⟩
      change ((swapCode C).Vᴴ * ((1 : Matrix Abar Abar ℂ) ⊗ₖ X) * (swapCode C).V)
          ⟨α, (j₁, i₁)⟩ ⟨β, (j₂, i₂)⟩ = _ at he
      rw [he, h]
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hj : j₁ = j₂ <;> simp [embedOut, embedIn, hj]
      · simp [embedOut, embedIn, hαβ]
  constructor
  · intro h X
    obtain ⟨f, hf⟩ := h X
    exact ⟨f, (hmat X f).mp hf⟩
  · intro h X
    obtain ⟨f, hf⟩ := h X
    exact ⟨f, (hmat X f).mpr hf⟩

private theorem swapCode_reconstructsOut_iff (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (swapCode C).ReconstructsOut ↔ C.ReconstructsIn := by
  have hinv : swapCode (swapCode C) = C := by
    cases C
    rfl
  rw [← swapCode_reconstructsIn_iff (swapCode C), hinv]

private theorem swapCode_hasComplementaryRecovery_iff
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (swapCode C).HasComplementaryRecovery ↔ C.HasComplementaryRecovery := by
  unfold SubalgebraCode.HasComplementaryRecovery
  rw [swapCode_reconstructsIn_iff, swapCode_reconstructsOut_iff, and_comm]

private theorem swapCode_boundaryStateA (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (ρ : MState (CodeIdx BulkIn BulkOut)) :
    (swapCode C).boundaryStateA (swapState ρ) = C.boundaryStateAbar ρ := by
  apply MState.ext_m
  ext b₁ b₂
  change (∑ a : A, ∑ c₂ : CodeIdx BulkOut BulkIn,
      (∑ c₁ : CodeIdx BulkOut BulkIn,
        (swapCode C).V (b₁, a) c₁ * (swapState ρ).m c₁ c₂) *
      star ((swapCode C).V (b₂, a) c₂)) =
    ∑ a : A, ∑ c₂ : CodeIdx BulkIn BulkOut,
      (∑ c₁ : CodeIdx BulkIn BulkOut,
        C.V (a, b₁) c₁ * ρ.m c₁ c₂) *
      star (C.V (a, b₂) c₂)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← swapIdxEquiv.sum_comp]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  congr 1
  exact swapIdxEquiv.sum_comp (fun c₁ => C.V (a, b₁) c₁ * ρ.m c₁ c₂)

private theorem swapCode_algStateIn (ρ : MState (CodeIdx BulkIn BulkOut)) :
    algStateIn (swapState ρ) = algStateOut ρ := by
  apply MState.ext_m
  ext ⟨α, j⟩ ⟨β, j'⟩
  change algMatIn (swapState ρ) ⟨α, j⟩ ⟨β, j'⟩ = algMatOut ρ ⟨α, j⟩ ⟨β, j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp [algMatIn, algMatOut, swapState, swapIdxEquiv]
  · simp [algMatIn, algMatOut, hαβ]

private theorem swapCode_sectorProb (ρ : MState (CodeIdx BulkIn BulkOut)) :
    sectorProb (swapState ρ) = sectorProb ρ := by
  ext α
  simp only [sectorProb, ProbDistribution.mk'_coe, Fintype.sum_prod_type, swapState,
    MState.relabel_m, Matrix.submatrix_apply, swapIdxEquiv, Equiv.coe_fn_mk]
  exact Finset.sum_comm

private theorem pure_encode_eq_pure_ket (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (c : CodeIdx BulkIn BulkOut) :
    C.encode (MState.pure (Ket.basis c)) =
      MState.pure ⟨fun x => C.V x c, by
        have hiso := congrFun₂ C.isometry c c
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hiso
        have hterm : ∀ x : A × Abar,
            star (C.V x c) * C.V x c = ((‖C.V x c‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [hterm] at hiso
        have hre := congrArg Complex.re hiso
        simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre⟩ := by
  apply MState.ext_m
  ext x y
  change (C.V * (MState.pure (Ket.basis c)).m * C.Vᴴ) x y = C.V x c * star (C.V y c)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply, Ket.basis,
    Ket.apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c₁ _ hc₁; simp [Ne.symm hc₁]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  · intro c₂ _ hc₂
    have h0 : ∑ c₁, C.V x c₁ *
        ((if c = c₁ then (1 : ℂ) else 0) * star (if c = c₂ then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun c₁ _ => by simp [Ne.symm hc₂]
    rw [h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ c) hm

private theorem swapCode_sectorAreaCoeff [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) (α : Sector) :
    (swapCode C).sectorAreaCoeff α = C.sectorAreaCoeff α := by
  unfold SubalgebraCode.sectorAreaCoeff SubalgebraCode.sectorAncillaA
    SubalgebraCode.sectorBasisStateA
  have hswap_pure : swapState (MState.pure (Ket.basis
      (⟨α, (Classical.arbitrary (BulkIn α), Classical.arbitrary (BulkOut α))⟩ :
        CodeIdx BulkIn BulkOut))) =
      MState.pure (Ket.basis
      (⟨α, (Classical.arbitrary (BulkOut α), Classical.arbitrary (BulkIn α))⟩ :
        CodeIdx BulkOut BulkIn)) := by
    apply MState.ext_m
    ext c₁ c₂
    simp only [swapState, MState.relabel_m, Matrix.submatrix_apply, MState.pure_apply,
      Ket.basis, Ket.apply]
    have h1 : (⟨α, (Classical.arbitrary (BulkIn α), Classical.arbitrary (BulkOut α))⟩ :
        CodeIdx BulkIn BulkOut) = swapIdxEquiv c₁ ↔
        (⟨α, (Classical.arbitrary (BulkOut α), Classical.arbitrary (BulkIn α))⟩ :
        CodeIdx BulkOut BulkIn) = c₁ := by
      rw [← swapIdxEquiv.injective.eq_iff]; rfl
    have h2 : (⟨α, (Classical.arbitrary (BulkIn α), Classical.arbitrary (BulkOut α))⟩ :
        CodeIdx BulkIn BulkOut) = swapIdxEquiv c₂ ↔
        (⟨α, (Classical.arbitrary (BulkOut α), Classical.arbitrary (BulkIn α))⟩ :
        CodeIdx BulkOut BulkIn) = c₂ := by
      rw [← swapIdxEquiv.injective.eq_iff]; rfl
    simp [h1, h2]
  rw [← hswap_pure, swapCode_boundaryStateA]
  change Sᵥₙ (C.encode (MState.pure (Ket.basis _))).traceLeft =
    Sᵥₙ (C.encode (MState.pure (Ket.basis _))).traceRight
  rw [pure_encode_eq_pure_ket]
  exact Sᵥₙ_of_partial_eq _

theorem reconstructsIn_iff_compressesOutToCommutant [∀ α, Nonempty (BulkIn α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    C.ReconstructsIn ↔ C.CompressesOutToCommutant := by
  constructor
  · intro hrec X
    rw [isInCommutant_iff_commutes]
    intro O hO
    obtain ⟨O_A, h1, h2⟩ := hrec O hO
    have h2' : C.Vᴴ * (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) = O * C.Vᴴ := by
      have hc := congrArg Matrix.conjTranspose h2
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose] using hc
    have hcomm : ((1 : Matrix A A ℂ) ⊗ₖ X) * (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) =
        (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    calc
      O * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V)
        = (O * C.Vᴴ) * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V := by simp only [Matrix.mul_assoc]
      _ = C.Vᴴ * ((O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X)) * C.V := by
          rw [← h2']; simp only [Matrix.mul_assoc]
      _ = C.Vᴴ * (((1 : Matrix A A ℂ) ⊗ₖ X) * (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ))) * C.V := by
          rw [hcomm]
      _ = C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * ((O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V) := by
          simp only [Matrix.mul_assoc]
      _ = (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V) * O := by
          rw [h1]; simp only [Matrix.mul_assoc]
  · intro hcomp
    refine of_unitaries_in_bulkAlgebra (P := fun O => ∃ O_A : Matrix A A ℂ,
      (O_A ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = C.V * O ∧
      (O_Aᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = C.V * Oᴴ) ?_ ?_ ?_
    · rintro X Y ⟨OX, hX1, hX2⟩ ⟨OY, hY1, hY2⟩
      refine ⟨OX + OY, ?_, ?_⟩
      · rw [Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add, hX1, hY1]
      · rw [Matrix.conjTranspose_add, Matrix.add_kronecker, Matrix.add_mul,
          Matrix.conjTranspose_add, Matrix.mul_add, hX2, hY2]
    · rintro z X ⟨OX, hX1, hX2⟩
      refine ⟨z • OX, ?_, ?_⟩
      · rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, hX1]
      · rw [Matrix.conjTranspose_smul, Matrix.smul_kronecker, Matrix.smul_mul,
          Matrix.conjTranspose_smul, Matrix.mul_smul, hX2]
    · intro U hU
      let L : Matrix A (CodeIdx BulkIn BulkOut × Abar) ℂ := fun a p => C.V (a, p.2) p.1
      let R : Matrix A (CodeIdx BulkIn BulkOut × Abar) ℂ :=
        L * (U.val ⊗ₖ (1 : Matrix Abar Abar ℂ))
      have hgram : Lᴴ * L = Rᴴ * R := by
        have hLL : ∀ (c₁ c₂ : CodeIdx BulkIn BulkOut) (b₁ b₂ : Abar),
            (Lᴴ * L) (c₁, b₁) (c₂, b₂) =
              (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) * C.V) c₁ c₂ := by
          intro c₁ c₂ b₁ b₂
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
            Matrix.kronecker_apply, Matrix.one_apply, Matrix.single_apply]
          simp only [L]
          symm
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b₂]
          · congr 1
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b₁]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · intro hm; exact absurd (Finset.mem_univ b₁) hm
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b _ => by simp [ha']
            · intro hm; exact absurd (Finset.mem_univ a) hm
          · intro b _ hb
            have h0 : ∑ a' : A, ∑ b' : Abar,
                star (C.V (a', b') c₁) * ((if a' = a then (1 : ℂ) else 0) *
                  if b₁ = b' ∧ b₂ = b then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by
                by_cases ha' : a' = a <;> simp [ha', Ne.symm hb]
            rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ b₂) hm
        have hcommG : (Lᴴ * L) * (U.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) =
            (U.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) * (Lᴴ * L) := by
          ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
          have hY : IsInCommutant
              (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) * C.V) :=
            hcomp (Matrix.single b₁ b₂ 1)
          have hcU := ((isInCommutant_iff_commutes _).mp hY) U.val hU
          have hentry := congrFun₂ hcU c₁ c₂
          rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
            mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          rw [Finset.sum_eq_single b₂]
          · symm
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            rw [Finset.sum_eq_single b₁]
            · simp only [↓reduceIte, hLL]
              exact hentry
            · intro b _ hb
              refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
            · intro hm; exact absurd (Finset.mem_univ b₁) hm
          · intro b _ hb
            refine Finset.sum_eq_zero fun c _ => by simp [hb]
          · intro hm; exact absurd (Finset.mem_univ b₂) hm
        calc
          Lᴴ * L = ((U.valᴴ * U.val) ⊗ₖ (1 : Matrix Abar Abar ℂ)) * (Lᴴ * L) := by
            rw [unitary_ct_mul U, Matrix.one_kronecker_one, Matrix.one_mul]
          _ = (U.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) *
                ((U.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) * (Lᴴ * L)) := by
            rw [← Matrix.mul_assoc (U.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)),
              ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          _ = (U.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) *
                ((Lᴴ * L) * (U.val ⊗ₖ (1 : Matrix Abar Abar ℂ))) := by
            rw [hcommG]
          _ = Rᴴ * R := by
            simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
      obtain ⟨UA, hUA⟩ := exists_unitary_mul_eq_of_gram_eq L R hgram
      have h1 : (UA.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V = C.V * U.val := by
        ext ⟨a, b⟩ c
        have hEntry := congrFun₂ hUA a (c, b)
        rw [Matrix.mul_apply, show R = L * (U.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) from rfl,
          Matrix.mul_apply] at hEntry
        simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, L,
          mul_ite, mul_one, mul_zero] at hEntry
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
        have hL :
            (∑ a' : A, ∑ b' : Abar, UA.val a a' * (if b = b' then 1 else 0) * C.V (a', b') c) =
            ∑ a' : A, UA.val a a' * C.V (a', b) c := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hm; exact absurd (Finset.mem_univ b) hm
        rw [hL, hEntry]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro hm; exact absurd (Finset.mem_univ b) hm
      refine ⟨UA.val, h1, ?_⟩
      calc
        (UA.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V
          = (UA.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * (C.V * U.val * U.valᴴ) := by
            rw [Matrix.mul_assoc, unitary_mul_ct U, Matrix.mul_one]
        _ = ((UA.valᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) *
              ((UA.val ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V)) * U.valᴴ := by
            rw [← h1]; simp only [Matrix.mul_assoc]
        _ = C.V * U.valᴴ := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              unitary_ct_mul UA, Matrix.one_kronecker_one, Matrix.one_mul]

theorem reconstructsOut_iff_compressesInToAlgebra [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    C.ReconstructsOut ↔ C.CompressesInToAlgebra := by
  rw [← swapCode_reconstructsIn_iff C, ← swapCode_compressesOut_iff C]
  exact reconstructsIn_iff_compressesOutToCommutant (swapCode C)

private theorem Sᵥₙ_conj_isometry {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] (ρ : MState dIn) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1) :
    Sᵥₙ (ρ.conj_isometry V hV) = Sᵥₙ ρ := by
  rw [Sᵥₙ_eq_trace_cfc, Sᵥₙ_eq_trace_cfc]
  change ((ρ.M.conj V).cfc Real.negMulLog).trace = _
  rw [cfc_isometry ρ.M V hV Real.negMulLog_zero]
  change (V * (ρ.M.cfc Real.negMulLog).mat * Vᴴ).trace.re = _
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  rfl

private theorem complementaryRecovery_forward_A
    [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (hrec : C.HasComplementaryRecovery) :
    (∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val C.areaOperator + Sᵥₙ (algStateIn ρ)) ∧
    (∀ ρ σ : MState (CodeIdx BulkIn BulkOut),
      qRelativeEnt (C.boundaryStateA ρ) (C.boundaryStateA σ) =
        qRelativeEnt (algStateIn ρ) (algStateIn σ)) := by
  let i₀ : ∀ α, BulkIn α := fun α => Classical.arbitrary (BulkIn α)
  let j₀ : ∀ α, BulkOut α := fun α => Classical.arbitrary (BulkOut α)
  let χ : ∀ α, MState A := fun α => C.sectorAncillaA α
  have hcompIn : C.CompressesInToAlgebra :=
    (reconstructsOut_iff_compressesInToAlgebra C).mp hrec.2
  let Φ : ∀ α, BulkIn α → BulkIn α → Matrix A A ℂ := fun α i₁ i₂ a₁ a₂ =>
    ∑ b : Abar, C.V (a₁, b) ⟨α, (i₁, j₀ α)⟩ * star (C.V (a₂, b) ⟨α, (i₂, j₀ α)⟩)
  have htrace_red : ∀ (a₁ a₂ : A) (c₁ c₂ : CodeIdx BulkIn BulkOut),
      (∑ b : Abar, C.V (a₁, b) c₁ * star (C.V (a₂, b) c₂)) =
        if h : c₁.1 = c₂.1 then
          if c₁.2.2 = h.symm ▸ c₂.2.2 then Φ c₁.1 c₁.2.1 (h.symm ▸ c₂.2.1) a₁ a₂ else 0
        else 0 := by
    intro a₁ a₂ c₁ c₂
    obtain ⟨f, hf⟩ := hcompIn (Matrix.single a₂ a₁ (1 : ℂ))
    have hE : ∀ (x y : CodeIdx BulkIn BulkOut),
        (C.Vᴴ * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V) y x =
          ∑ b : Abar, C.V (a₁, b) x * star (C.V (a₂, b) y) := by
      intro x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro b' _ hb'; simp [hb']
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
        · intro hm; exact absurd (Finset.mem_univ a₂) hm
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b _ => ?_
        have h0 : ∑ a'' : A, ∑ b'' : Abar,
            star (C.V (a'', b'') y) * ((if a₂ = a'' ∧ a₁ = a' then (1 : ℂ) else 0) *
              if b'' = b then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun b'' _ => by
            by_cases h1 : a₂ = a'' <;> simp [h1, Ne.symm ha']
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ a₁) hm
    rcases c₁ with ⟨α, ⟨i₁, j₁⟩⟩
    rcases c₂ with ⟨β, ⟨i₂, j₂⟩⟩
    have h1 := congrFun₂ hf ⟨β, (i₂, j₂)⟩ ⟨α, (i₁, j₁)⟩
    rw [hE] at h1
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceDIte]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Φ]
        have h2 := congrFun₂ hf ⟨α, (i₂, j₀ α)⟩ ⟨α, (i₁, j₀ α)⟩
        rw [hE] at h2
        simp only [embedIn, ↓reduceDIte, ↓reduceIte] at h1 h2
        exact h1.trans h2.symm
      · simp only [hj, ↓reduceIte]
        simp only [embedIn, ↓reduceDIte, Ne.symm hj, ↓reduceIte] at h1
        exact h1
    · simp only [hαβ, ↓reduceDIte]
      simp only [embedIn, Ne.symm hαβ, ↓reduceDIte] at h1
      exact h1
  have hboundary_Phi : ∀ (ρ : MState (CodeIdx BulkIn BulkOut)) (a₁ a₂ : A),
      (C.boundaryStateA ρ).m a₁ a₂ =
        ∑ α : Sector, ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
          (algStateIn ρ).m ⟨α, i₁⟩ ⟨α, i₂⟩ * Φ α i₁ i₂ a₁ a₂ := by
    intro ρ a₁ a₂
    change (∑ b : Abar, ∑ c₂ : CodeIdx BulkIn BulkOut,
        (∑ c₁ : CodeIdx BulkIn BulkOut, C.V (a₁, b) c₁ * ρ.m c₁ c₂) *
          star (C.V (a₂, b) c₂)) = _
    have hrearr : (∑ b : Abar, ∑ c₂ : CodeIdx BulkIn BulkOut,
        (∑ c₁ : CodeIdx BulkIn BulkOut, C.V (a₁, b) c₁ * ρ.m c₁ c₂) *
          star (C.V (a₂, b) c₂)) =
        ∑ c₁ : CodeIdx BulkIn BulkOut, ∑ c₂ : CodeIdx BulkIn BulkOut,
          ρ.m c₁ c₂ * (∑ b : Abar, C.V (a₁, b) c₁ * star (C.V (a₂, b) c₂)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ b : Abar, ∑ c₂ : CodeIdx BulkIn BulkOut, ∑ c₁ : CodeIdx BulkIn BulkOut,
            C.V (a₁, b) c₁ * ρ.m c₁ c₂ * star (C.V (a₂, b) c₂)
          = ∑ c₂ : CodeIdx BulkIn BulkOut, ∑ b : Abar, ∑ c₁ : CodeIdx BulkIn BulkOut,
              C.V (a₁, b) c₁ * ρ.m c₁ c₂ * star (C.V (a₂, b) c₂) := Finset.sum_comm
        _ = ∑ c₂ : CodeIdx BulkIn BulkOut, ∑ c₁ : CodeIdx BulkIn BulkOut, ∑ b : Abar,
              C.V (a₁, b) c₁ * ρ.m c₁ c₂ * star (C.V (a₂, b) c₂) := by
            refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_comm
        _ = ∑ c₁ : CodeIdx BulkIn BulkOut, ∑ c₂ : CodeIdx BulkIn BulkOut, ∑ b : Abar,
              C.V (a₁, b) c₁ * ρ.m c₁ c₂ * star (C.V (a₂, b) c₂) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
              Finset.sum_congr rfl fun b _ => by ring
    rw [hrearr]
    simp_rw [htrace_red a₁ a₂]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i₁ : BulkIn α, ∀ j₁ : BulkOut α,
        (∑ c₂ : CodeIdx BulkIn BulkOut, ρ.m ⟨α, (i₁, j₁)⟩ c₂ *
          if h : α = c₂.1 then
            if j₁ = h.symm ▸ c₂.2.2 then Φ α i₁ (h.symm ▸ c₂.2.1) a₁ a₂ else 0
          else 0) =
        ∑ i₂ : BulkIn α, ρ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₁)⟩ * Φ α i₁ i₂ a₁ a₂ := by
      intro i₁ j₁
      rw [Fintype.sum_sigma, Finset.sum_eq_single α]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₂ _ hj₂; simp [Ne.symm hj₂]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · intro β _ hβα
        refine Finset.sum_eq_zero fun p _ => by simp [Ne.symm hβα]
      · intro hm; exact absurd (Finset.mem_univ α) hm
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    change ∑ j : BulkOut α, ρ.m ⟨α, (i₁, j)⟩ ⟨α, (i₂, j)⟩ = algMatIn ρ ⟨α, i₁⟩ ⟨α, i₂⟩
    simp [algMatIn]
  obtain ⟨R, hR1, hR2⟩ :
      ∃ R : ∀ α, BulkIn α → Matrix A A ℂ,
        (∀ α (i : BulkIn α),
          (R α i ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V =
            C.V * embedIn (singleInMat α i (i₀ α))) ∧
        (∀ α (i : BulkIn α),
          ((R α i)ᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V =
            C.V * (embedIn (singleInMat α i (i₀ α)))ᴴ) :=
    ⟨fun α i => (hrec.1 (embedIn (singleInMat α i (i₀ α))) ⟨singleInMat α i (i₀ α), rfl⟩).choose,
      fun α i =>
        (hrec.1 (embedIn (singleInMat α i (i₀ α))) ⟨singleInMat α i (i₀ α), rfl⟩).choose_spec.1,
      fun α i =>
        (hrec.1 (embedIn (singleInMat α i (i₀ α))) ⟨singleInMat α i (i₀ α), rfl⟩).choose_spec.2⟩
  have hχ_mat : ∀ α a₁ a₂, (χ α).m a₁ a₂ = Φ α (i₀ α) (i₀ α) a₁ a₂ := by
    intro α a₁ a₂
    change (C.boundaryStateA (MState.pure (Ket.basis ⟨α, (i₀ α, j₀ α)⟩))).m a₁ a₂ = _
    rw [SubalgebraCode.boundaryStateA, pure_encode_eq_pure_ket]
    rfl
  have hR_act : ∀ α (i : BulkIn α) (a : A) (b : Abar),
      ∑ a' : A, R α i a a' * C.V (a', b) ⟨α, (i₀ α, j₀ α)⟩ = C.V (a, b) ⟨α, (i, j₀ α)⟩ := by
    intro α i a b
    have h := congrFun₂ (hR1 α i) (a, b) ⟨α, (i₀ α, j₀ α)⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_sigma, embedIn] at h
    have hL : (∑ a' : A, ∑ b' : Abar, R α i a a' * (if b = b' then 1 else 0) *
        C.V (a', b') ⟨α, (i₀ α, j₀ α)⟩) =
        ∑ a' : A, R α i a a' * C.V (a', b) ⟨α, (i₀ α, j₀ α)⟩ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hR_rhs : (∑ γ : Sector, ∑ i' : BulkIn γ, ∑ j' : BulkOut γ, C.V (a, b) ⟨γ, (i', j')⟩ *
        if hγ : γ = α then
          if j' = hγ.symm ▸ j₀ α then singleInMat α i (i₀ α) γ i' (hγ.symm ▸ i₀ α) else 0
        else 0) = C.V (a, b) ⟨α, (i, j₀ α)⟩ := by
      rw [Finset.sum_eq_single α]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (j₀ α)]
          · simp [singleInMat_eq]
          · intro j' _ hj'; simp [hj']
          · intro hm; exact absurd (Finset.mem_univ (j₀ α)) hm
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ => by
            by_cases hj' : j' = j₀ α <;> simp [hj', singleInMat_eq, Ne.symm hi']
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => by simp [hγα]
      · intro hm; exact absurd (Finset.mem_univ α) hm
    rw [hL, hR_rhs] at h
    exact h
  have hR_Phi : ∀ α (i₁ i₂ : BulkIn α), R α i₁ * (χ α).m * (R α i₂)ᴴ = Φ α i₁ i₂ := by
    intro α i₁ i₂
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hχ_mat, Φ]
    have h1 : (∑ x : A, (∑ y : A, R α i₁ a₁ y *
          (∑ b : Abar, C.V (y, b) ⟨α, (i₀ α, j₀ α)⟩ * star (C.V (x, b) ⟨α, (i₀ α, j₀ α)⟩))) *
          star (R α i₂ a₂ x)) =
        ∑ b : Abar, (∑ y : A, R α i₁ a₁ y * C.V (y, b) ⟨α, (i₀ α, j₀ α)⟩) *
          star (∑ x : A, R α i₂ a₂ x * C.V (x, b) ⟨α, (i₀ α, j₀ α)⟩) := by
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ x : A, ∑ y : A, ∑ b : Abar,
            R α i₁ a₁ y * (C.V (y, b) ⟨α, (i₀ α, j₀ α)⟩ * star (C.V (x, b) ⟨α, (i₀ α, j₀ α)⟩)) *
              star (R α i₂ a₂ x)
          = ∑ x : A, ∑ b : Abar, ∑ y : A,
              R α i₁ a₁ y * (C.V (y, b) ⟨α, (i₀ α, j₀ α)⟩ * star (C.V (x, b) ⟨α, (i₀ α, j₀ α)⟩)) *
                star (R α i₂ a₂ x) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ b : Abar, ∑ x : A, ∑ y : A,
              R α i₁ a₁ y * (C.V (y, b) ⟨α, (i₀ α, j₀ α)⟩ * star (C.V (x, b) ⟨α, (i₀ α, j₀ α)⟩)) *
                star (R α i₂ a₂ x) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    simp_rw [hR_act]
  have hR_orth : ∀ (α β : Sector) (i₁ : BulkIn α) (i₂ : BulkIn β),
      (R α i₁)ᴴ * R β i₂ * (χ β).m =
        if (⟨α, i₁⟩ : BulkInIdx BulkIn) = ⟨β, i₂⟩ then (χ β).m else 0 := by
    intro α β i₁ i₂
    let M : Matrix A A ℂ := (R α i₁)ᴴ * R β i₂
    have hact2 : ∀ (a : A) (b : Abar),
        ∑ a' : A, M a a' * C.V (a', b) ⟨β, (i₀ β, j₀ β)⟩ =
          if (⟨α, i₁⟩ : BulkInIdx BulkIn) = ⟨β, i₂⟩ then C.V (a, b) ⟨β, (i₀ β, j₀ β)⟩ else 0 := by
      intro a b
      have hmul : (M ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V =
          C.V * ((embedIn (singleInMat α i₁ (i₀ α)))ᴴ * embedIn (singleInMat β i₂ (i₀ β))) := by
        calc
          (M ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V
            = ((R α i₁)ᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) *
                ((R β i₂ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          _ = ((R α i₁)ᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) *
                (C.V * embedIn (singleInMat β i₂ (i₀ β))) := by rw [hR1 β i₂]
          _ = (((R α i₁)ᴴ ⊗ₖ (1 : Matrix Abar Abar ℂ)) * C.V) *
                embedIn (singleInMat β i₂ (i₀ β)) := by rw [Matrix.mul_assoc]
          _ = _ := by rw [hR2 α i₁, Matrix.mul_assoc]
      rw [embedIn_conjTranspose, embedIn_mul] at hmul
      have h := congrFun₂ hmul (a, b) ⟨β, (i₀ β, j₀ β)⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at h
      simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply] at h
      have hL : (∑ a' : A, ∑ b' : Abar, M a a' * (if b = b' then 1 else 0) *
          C.V (a', b') ⟨β, (i₀ β, j₀ β)⟩) =
          ∑ a' : A, M a a' * C.V (a', b) ⟨β, (i₀ β, j₀ β)⟩ := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [hL] at h
      rw [h]
      by_cases hEq : (⟨α, i₁⟩ : BulkInIdx BulkIn) = ⟨β, i₂⟩
      · cases hEq
        simp only [↓reduceIte, Fintype.sum_sigma]
        rw [Finset.sum_eq_single α]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single (i₀ α)]
          · rw [Finset.sum_eq_single (j₀ α)]
            · simp [embedIn, singleInMat_eq, Matrix.mul_apply, Matrix.single_apply]
            · intro j' _ hj'; simp [embedIn, hj']
            · intro hm; exact absurd (Finset.mem_univ (j₀ α)) hm
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j' _ => ?_
            simp only [embedIn, ↓reduceDIte, singleInMat_eq]
            by_cases hj' : j' = j₀ α
            · subst hj'
              simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.single_apply]
              rw [Finset.sum_eq_zero (fun x _ => by simp [Ne.symm hi']), mul_zero]
            · simp [hj']
          · intro hm; exact absurd (Finset.mem_univ (i₀ α)) hm
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun p _ => by simp [embedIn, hγα]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      · simp only [hEq, ↓reduceIte, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun p _ => ?_
        by_cases hγβ : γ = β
        · subst hγβ
          simp only [embedIn, ↓reduceDIte]
          by_cases hαβ : α = γ
          · subst hαβ
            have hi : i₁ ≠ i₂ := fun hi => hEq (by rw [hi])
            by_cases hj : p.2 = j₀ α
            · simp only [hj, ↓reduceIte, singleInMat_eq, Matrix.mul_apply,
                Matrix.conjTranspose_apply, Matrix.single_apply]
              rw [Finset.sum_eq_zero (fun x _ => by
                by_cases hx : i₁ = x
                · subst hx; simp [Ne.symm hi]
                · simp [hx]), mul_zero]
            · simp [hj]
          · simp [singleInMat_ne α i₁ (i₀ α) (Ne.symm hαβ)]
        · simp [embedIn, hγβ]
    change M * (χ β).m = _
    ext a₁ a₂
    rw [Matrix.mul_apply]
    simp only [hχ_mat, Φ]
    have hsum : (∑ x : A, M a₁ x *
          ∑ b : Abar, C.V (x, b) ⟨β, (i₀ β, j₀ β)⟩ * star (C.V (a₂, b) ⟨β, (i₀ β, j₀ β)⟩)) =
        ∑ b : Abar, (∑ x : A, M a₁ x * C.V (x, b) ⟨β, (i₀ β, j₀ β)⟩) *
          star (C.V (a₂, b) ⟨β, (i₀ β, j₀ β)⟩) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    simp_rw [hact2]
    by_cases hEq : (⟨α, i₁⟩ : BulkInIdx BulkIn) = ⟨β, i₂⟩
    · simp only [hEq, ↓reduceIte, hχ_mat, Φ]
    · simp [hEq]
  let A₂ : Sector → Type _ := fun α => { r : A // 0 < (χ α).M.H.eigenvalues r }
  let lam : ∀ α, A₂ α → ℝ := fun α r => (χ α).M.H.eigenvalues r.val
  have hlam_sum : ∀ α, ∑ r : A₂ α, lam α r = 1 := fun α => by
    have htot : ∑ r : A, (χ α).M.H.eigenvalues r = 1 := by
      rw [HermitianMat.sum_eigenvalues_eq_trace, (χ α).tr]
    rw [← htot]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : A => 0 < (χ α).M.H.eigenvalues r)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : A => ¬ 0 < (χ α).M.H.eigenvalues r),
        (χ α).M.H.eigenvalues r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hle : (χ α).M.H.eigenvalues r ≤ 0 := not_lt.mp (Finset.mem_filter.mp hr).2
      exact le_antisymm hle ((χ α).psd.eigenvalues_nonneg r)
    rw [hz, add_zero]
    exact Finset.sum_subtype (p := fun r : A => 0 < (χ α).M.H.eigenvalues r)
      (Finset.univ.filter (fun r : A => 0 < (χ α).M.H.eigenvalues r))
      (fun _ => by simp) (fun r => (χ α).M.H.eigenvalues r)
  have hlam_S : ∀ α, ∑ r : A₂ α, Real.negMulLog (lam α r) = Sᵥₙ (χ α) := fun α => by
    change ∑ r : A₂ α, Real.negMulLog ((χ α).M.H.eigenvalues r.val) =
      ∑ r : A, Real.negMulLog ((χ α).M.H.eigenvalues r)
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : A => 0 < (χ α).M.H.eigenvalues r)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : A => ¬ 0 < (χ α).M.H.eigenvalues r),
        Real.negMulLog ((χ α).M.H.eigenvalues r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hle : (χ α).M.H.eigenvalues r ≤ 0 := not_lt.mp (Finset.mem_filter.mp hr).2
      have h0 : (χ α).M.H.eigenvalues r = 0 := le_antisymm hle ((χ α).psd.eigenvalues_nonneg r)
      rw [h0, Real.negMulLog_zero]
    rw [hz, add_zero]
    exact Finset.sum_subtype (p := fun r : A => 0 < (χ α).M.H.eigenvalues r)
      (Finset.univ.filter (fun r : A => 0 < (χ α).M.H.eigenvalues r))
      (fun _ => by simp) (fun r => Real.negMulLog ((χ α).M.H.eigenvalues r))
  let W : Matrix A (Σ p : Σ α : Sector, A₂ α, BulkIn p.1) ℂ := fun a q =>
    (R q.1.1 q.2).mulVec ((χ q.1.1).M.H.eigenvectorBasis q.1.2.val).ofLp a
  have hW : Wᴴ * W = 1 := by
    ext ⟨⟨α, r₁⟩, i₁⟩ ⟨⟨β, r₂⟩, i₂⟩
    have hlam2 : ((lam β r₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r₂.property.ne'
    apply mul_left_cancel₀ hlam2
    have hvev : (χ β).m.mulVec ((χ β).M.H.eigenvectorBasis r₂.val).ofLp =
        ((lam β r₂ : ℝ) : ℂ) • ((χ β).M.H.eigenvectorBasis r₂.val).ofLp :=
      (χ β).M.H.mulVec_eigenvectorBasis r₂.val
    have hWW_dot : (Wᴴ * W) ⟨⟨α, r₁⟩, i₁⟩ ⟨⟨β, r₂⟩, i₂⟩ =
        star ((χ α).M.H.eigenvectorBasis r₁.val).ofLp ⬝ᵥ
          ((R α i₁)ᴴ * R β i₂).mulVec ((χ β).M.H.eigenvectorBasis r₂.val).ofLp := by
      rw [Matrix.mul_apply]
      change star ((R α i₁).mulVec ((χ α).M.H.eigenvectorBasis r₁.val).ofLp) ⬝ᵥ
          (R β i₂).mulVec ((χ β).M.H.eigenvectorBasis r₂.val).ofLp = _
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hLHS : ((lam β r₂ : ℝ) : ℂ) * (Wᴴ * W) ⟨⟨α, r₁⟩, i₁⟩ ⟨⟨β, r₂⟩, i₂⟩ =
        star ((χ α).M.H.eigenvectorBasis r₁.val).ofLp ⬝ᵥ
          ((R α i₁)ᴴ * R β i₂ * (χ β).m).mulVec ((χ β).M.H.eigenvectorBasis r₂.val).ofLp := by
      rw [← Matrix.mulVec_mulVec, hvev, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hWW_dot]
    rw [hLHS, hR_orth]
    by_cases hEq : (⟨α, i₁⟩ : BulkInIdx BulkIn) = ⟨β, i₂⟩
    · cases hEq
      simp only [↓reduceIte, hvev, dotProduct_smul, smul_eq_mul]
      have hin : star ((χ α).M.H.eigenvectorBasis r₁.val).ofLp ⬝ᵥ
          ((χ α).M.H.eigenvectorBasis r₂.val).ofLp = if r₁ = r₂ then 1 else 0 := by
        have horth := (orthonormal_iff_ite.mp (χ α).M.H.eigenvectorBasis.orthonormal) r₁.val r₂.val
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
        have hsub : r₁.val = r₂.val ↔ r₁ = r₂ := Subtype.ext_iff.symm
        simpa [hsub] using horth
      rw [hin]
      by_cases hr : r₁ = r₂
      · subst hr; simp
      · have hne : (⟨⟨α, r₁⟩, i₁⟩ : Σ p : Σ γ : Sector, A₂ γ, BulkIn p.1) ≠ ⟨⟨α, r₂⟩, i₁⟩ := by
          intro h
          apply hr
          have h1 := congrArg Sigma.fst h
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
          exact h1
        simp [hr, hne]
    · have hne : (⟨⟨α, r₁⟩, i₁⟩ : Σ p : Σ γ : Sector, A₂ γ, BulkIn p.1) ≠ ⟨⟨β, r₂⟩, i₂⟩ := by
        intro h
        cases h
        exact hEq rfl
      simp [hEq, hne]
  have hχ_spec : ∀ α, (χ α).m = ∑ r : A₂ α, ((lam α r : ℝ) : ℂ) •
      Matrix.vecMulVec ((χ α).M.H.eigenvectorBasis r.val).ofLp
        (star ((χ α).M.H.eigenvectorBasis r.val).ofLp) := fun α => by
    have hs : (χ α).m = (χ α).M.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun r => ((χ α).M.H.eigenvalues r : ℂ)) *
        (χ α).M.H.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        (χ α).M.H.spectral_theorem
    ext a₁ a₂
    conv_lhs => rw [hs]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : A => 0 < (χ α).M.H.eigenvalues r)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : A => ¬ 0 < (χ α).M.H.eigenvalues r),
        ((χ α).M.H.eigenvectorBasis r).ofLp a₁ * ((χ α).M.H.eigenvalues r : ℂ) *
          star (((χ α).M.H.eigenvectorBasis r).ofLp a₂) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h0 : (χ α).M.H.eigenvalues r = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hr).2) ((χ α).psd.eigenvalues_nonneg r)
      simp [h0]
    rw [hz, add_zero]
    rw [Finset.sum_subtype (p := fun r : A => 0 < (χ α).M.H.eigenvalues r)
      (Finset.univ.filter (fun r : A => 0 < (χ α).M.H.eigenvalues r))
      (fun _ => by simp)]
    refine Finset.sum_congr rfl fun r _ => by ring
  let blockFamily : MState (CodeIdx BulkIn BulkOut) →
      ∀ p : Σ α : Sector, A₂ α, HermitianMat (BulkIn p.1) ℂ := fun ρ p =>
    (lam p.1 p.2 * (sectorProb ρ p.1 : ℝ)) • (sectorStateIn ρ p.1).M
  let blockTensor : MState (CodeIdx BulkIn BulkOut) →
      MState (Σ p : Σ α : Sector, A₂ α, BulkIn p.1) := fun ρ =>
    { M := blockDiagHerm (blockFamily ρ)
      nonneg := by
        rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(blockDiagHerm _).H, fun x => ?_⟩
        have hquad : star x ⬝ᵥ (blockDiagHerm (blockFamily ρ)).mat.mulVec x =
            ∑ p : Σ α : Sector, A₂ α,
              ((lam p.1 p.2 * (sectorProb ρ p.1 : ℝ) : ℝ) : ℂ) *
                (star (fun i => x ⟨p, i⟩) ⬝ᵥ
                  (sectorStateIn ρ p.1).m.mulVec (fun i => x ⟨p, i⟩)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
            blockDiagHerm, HermitianMat.mat, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single r]
            · simp only [blockDiagMat_same, blockFamily]
              refine Finset.sum_congr rfl fun i' _ => ?_
              have hsm : ((lam α r * (sectorProb ρ α : ℝ)) • (sectorStateIn ρ α).M).mat i i' =
                  ((lam α r * (sectorProb ρ α : ℝ) : ℝ) : ℂ) * (sectorStateIn ρ α).m i i' := rfl
              change star (x ⟨⟨α, r⟩, i⟩) *
                  (((lam α r * (sectorProb ρ α : ℝ)) • (sectorStateIn ρ α).M).mat i i' *
                    x ⟨⟨α, r⟩, i'⟩) =
                ((lam α r * (sectorProb ρ α : ℝ) : ℝ) : ℂ) *
                  (star (x ⟨⟨α, r⟩, i⟩) * ((sectorStateIn ρ α).m i i' * x ⟨⟨α, r⟩, i'⟩))
              rw [hsm]
              ring
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun i' _ => by
                have hne : (⟨α, r⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨α, r'⟩ := fun h => hr' (by cases h; rfl)
                simp [blockDiagMat_ne _ hne]
            · intro hm; exact absurd (Finset.mem_univ r) hm
          · intro β _ hβα
            refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i' _ => by
              have hne : (⟨α, r⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨β, r'⟩ :=
                fun h => hβα (congrArg Sigma.fst h).symm
              simp [blockDiagMat_ne _ hne]
          · intro hm; exact absurd (Finset.mem_univ α) hm
        rw [hquad]
        refine Finset.sum_nonneg fun p _ => mul_nonneg
          (Complex.zero_le_real.mpr (mul_nonneg p.2.property.le (sectorProb ρ p.1).property.1))
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (sectorStateIn ρ p.1).psd).2 _)
      tr := by
        rw [blockDiagHerm_trace, Fintype.sum_sigma]
        have h1 : ∀ α : Sector, ∑ r : A₂ α, (blockFamily ρ ⟨α, r⟩).trace =
            (sectorProb ρ α : ℝ) := fun α => by
          simp_rw [blockFamily, HermitianMat.trace_smul, (sectorStateIn ρ α).tr, mul_one,
            ← Finset.sum_mul, hlam_sum α, one_mul]
        simp_rw [h1]
        exact (sectorProb ρ).normalized }
  have hbm : ∀ (τ : MState (CodeIdx BulkIn BulkOut))
      (q₁ q₂ : Σ p : Σ α : Sector, A₂ α, BulkIn p.1),
      (blockTensor τ).m q₁ q₂ =
        blockDiagMat (F := fun p : Σ α : Sector, A₂ α => BulkIn p.1)
          (fun p => (blockFamily τ p).mat) q₁ q₂ :=
    fun _ _ _ => rfl
  have hboundary_iso : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      C.boundaryStateA ρ = (blockTensor ρ).conj_isometry W hW := by
    intro ρ
    apply MState.ext_m
    ext a₁ a₂
    rw [hboundary_Phi]
    change _ = (W * (blockTensor ρ).m * Wᴴ) a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, hbm]
    have hblock : ∀ α (i₁ i₂ : BulkIn α),
        (algStateIn ρ).m ⟨α, i₁⟩ ⟨α, i₂⟩ =
          (((sectorProb ρ α : ℝ) : ℂ) * (sectorStateIn ρ α).m i₁ i₂) := by
      intro α i₁ i₂
      have h := congrFun₂ (congrArg HermitianMat.mat (algStateIn_eq_blockDiag ρ)) ⟨α, i₁⟩ ⟨α, i₂⟩
      simpa only [blockDiagHerm, HermitianMat.mat_mk, blockDiagMat_same, HermitianMat.mat_smul,
        Matrix.smul_apply, smul_eq_mul] using h
    have hRHS : (∑ α : Sector, ∑ r : A₂ α, ∑ i₂ : BulkIn α,
          (∑ β : Sector, ∑ r' : A₂ β, ∑ i₁ : BulkIn β,
            W a₁ ⟨⟨β, r'⟩, i₁⟩ *
              blockDiagMat (fun p => (blockFamily ρ p).mat) ⟨⟨β, r'⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩) *
          star (W a₂ ⟨⟨α, r⟩, i₂⟩)) =
        ∑ α : Sector, ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
          (((sectorProb ρ α : ℝ) : ℂ) * (sectorStateIn ρ α).m i₁ i₂) *
            (∑ r : A₂ α, ((lam α r : ℝ) : ℂ) * W a₁ ⟨⟨α, r⟩, i₁⟩ * star (W a₂ ⟨⟨α, r⟩, i₂⟩)) := by
      have hstep : ∀ α (r : A₂ α) (i₂ : BulkIn α),
          (∑ β : Sector, ∑ r' : A₂ β, ∑ i₁ : BulkIn β,
            W a₁ ⟨⟨β, r'⟩, i₁⟩ *
              blockDiagMat (fun p => (blockFamily ρ p).mat) ⟨⟨β, r'⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩) =
          ∑ i₁ : BulkIn α, W a₁ ⟨⟨α, r⟩, i₁⟩ *
            (((lam α r * (sectorProb ρ α : ℝ) : ℝ) : ℂ) * (sectorStateIn ρ α).m i₁ i₂) := by
        intro α r i₂
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [blockDiagMat_same]
            rfl
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun i₁ _ => by
              have hne : (⟨α, r'⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨α, r⟩ := fun h => hr' (by cases h; rfl)
              rw [blockDiagMat_ne _ hne, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ r) hm
        · intro β _ hβα
          refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i₁ _ => by
            have hne : (⟨β, r'⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨α, r⟩ :=
              fun h => hβα (congrArg Sigma.fst h)
            rw [blockDiagMat_ne _ hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      simp_rw [hstep]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      calc
        ∑ r : A₂ α, ∑ i₂ : BulkIn α, ∑ i₁ : BulkIn α,
            W a₁ ⟨⟨α, r⟩, i₁⟩ * (((lam α r : ℝ) : ℂ) * ((sectorProb ρ α : ℝ) : ℂ) *
              (sectorStateIn ρ α).m i₁ i₂) * star (W a₂ ⟨⟨α, r⟩, i₂⟩)
          = ∑ i₂ : BulkIn α, ∑ r : A₂ α, ∑ i₁ : BulkIn α,
              W a₁ ⟨⟨α, r⟩, i₁⟩ * (((lam α r : ℝ) : ℂ) * ((sectorProb ρ α : ℝ) : ℂ) *
                (sectorStateIn ρ α).m i₁ i₂) * star (W a₂ ⟨⟨α, r⟩, i₂⟩) := Finset.sum_comm
        _ = ∑ i₂ : BulkIn α, ∑ i₁ : BulkIn α, ∑ r : A₂ α,
              W a₁ ⟨⟨α, r⟩, i₁⟩ * (((lam α r : ℝ) : ℂ) * ((sectorProb ρ α : ℝ) : ℂ) *
                (sectorStateIn ρ α).m i₁ i₂) * star (W a₂ ⟨⟨α, r⟩, i₂⟩) := by
            refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm
        _ = ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α, ∑ r : A₂ α,
              W a₁ ⟨⟨α, r⟩, i₁⟩ * (((lam α r : ℝ) : ℂ) * ((sectorProb ρ α : ℝ) : ℂ) *
                (sectorStateIn ρ α).m i₁ i₂) * star (W a₂ ⟨⟨α, r⟩, i₂⟩) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
              Finset.sum_congr rfl fun r _ => by ring
    rw [hRHS]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => ?_
    rw [hblock α i₁ i₂]
    congr 1
    rw [← hR_Phi α i₁ i₂, hχ_spec α]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc ((lam α r : ℝ) : ℂ)]
    congr 1
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, W, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  constructor
  · intro ρ
    rw [hboundary_iso ρ, Sᵥₙ_conj_isometry, Sᵥₙ_eq_trace_cfc]
    change ((blockDiagHerm (blockFamily ρ)).cfc Real.negMulLog).trace = _
    rw [blockDiagHerm_cfc, blockDiagHerm_trace, Fintype.sum_sigma]
    have hsplit : ∀ α : Sector,
        ∑ r : A₂ α, ((blockFamily ρ ⟨α, r⟩).cfc Real.negMulLog).trace =
        (sectorProb ρ α : ℝ) * Sᵥₙ (χ α) +
          (H₁ (sectorProb ρ α) + (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α)) := by
      intro α
      have hterm : ∀ r : A₂ α,
          ((blockFamily ρ ⟨α, r⟩).cfc Real.negMulLog).trace =
          (sectorProb ρ α : ℝ) * Real.negMulLog (lam α r) +
            lam α r * (H₁ (sectorProb ρ α) + (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α)) := by
        intro r
        let pr : Prob := ⟨lam α r, r.property.le, by
          rw [← hlam_sum α]
          exact Finset.single_le_sum (fun x _ => x.property.le) (Finset.mem_univ r)⟩
        have hmul : (lam α r * (sectorProb ρ α : ℝ)) = ((pr * sectorProb ρ α : Prob) : ℝ) := rfl
        change (((lam α r * (sectorProb ρ α : ℝ)) • (sectorStateIn ρ α).M).cfc
          Real.negMulLog).trace = _
        rw [hmul, trace_cfc_negMulLog_smul]
        change Real.negMulLog (lam α r * (sectorProb ρ α : ℝ)) +
            (lam α r * (sectorProb ρ α : ℝ)) * Sᵥₙ (sectorStateIn ρ α) = _
        rw [negMulLog_mul_of_nonneg r.property.le (sectorProb ρ α).property.1]
        change lam α r * H₁ (sectorProb ρ α) + (sectorProb ρ α : ℝ) * Real.negMulLog (lam α r) +
            (lam α r * (sectorProb ρ α : ℝ)) * Sᵥₙ (sectorStateIn ρ α) = _
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hlam_S α, hlam_sum α,
        one_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      SubalgebraCode.areaOperator, exp_val_centerHerm, algebraicEntropyIn_eq_shannon_add_avg]
    rfl
  · intro ρ σ
    have hne_code : Nonempty (CodeIdx BulkIn BulkOut) := ρ.nonempty
    let x₀ : BulkInIdx BulkIn := ⟨(Classical.choice hne_code).1, (Classical.choice hne_code).2.1⟩
    let K_enc : (Σ α : Sector, A₂ α) → Matrix A (BulkInIdx BulkIn) ℂ := fun p a q =>
      if h : q.1 = p.1 then ((Real.sqrt (lam p.1 p.2) : ℝ) : ℂ) * W a ⟨p, h ▸ q.2⟩ else 0
    have hK_enc : ∑ p : Σ α : Sector, A₂ α, (K_enc p)ᴴ * K_enc p = 1 := by
      ext ⟨α, i₁⟩ ⟨β, i₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_sigma]
      by_cases hαβ : α = β
      · subst hαβ
        rw [Finset.sum_eq_single α]
        · have hterm : ∀ r : A₂ α,
              ∑ a : A, star (K_enc ⟨α, r⟩ a ⟨α, i₁⟩) * K_enc ⟨α, r⟩ a ⟨α, i₂⟩ =
                ((lam α r : ℝ) : ℂ) * if i₁ = i₂ then 1 else 0 := fun r => by
            have hsq : star (((Real.sqrt (lam α r) : ℝ) : ℂ)) * ((Real.sqrt (lam α r) : ℝ) : ℂ) =
                ((lam α r : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                Real.mul_self_sqrt r.property.le]
            have hW_entry := congrFun₂ hW ⟨⟨α, r⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
              Sigma.mk.inj_iff, heq_eq_eq, true_and] at hW_entry
            calc
              ∑ a : A, star (K_enc ⟨α, r⟩ a ⟨α, i₁⟩) * K_enc ⟨α, r⟩ a ⟨α, i₂⟩
                = (star (((Real.sqrt (lam α r) : ℝ) : ℂ)) * ((Real.sqrt (lam α r) : ℝ) : ℂ)) *
                    ∑ a : A, star (W a ⟨⟨α, r⟩, i₁⟩) * W a ⟨⟨α, r⟩, i₂⟩ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => by
                    simp only [K_enc, ↓reduceDIte, star_mul']
                    ring
              _ = ((lam α r : ℝ) : ℂ) * if i₁ = i₂ then 1 else 0 := by
                  rw [hsq, hW_entry]
          simp_rw [hterm]
          rw [← Finset.sum_mul]
          have hsumC : (∑ r : A₂ α, ((lam α r : ℝ) : ℂ)) = 1 := by exact_mod_cast hlam_sum α
          rw [hsumC, one_mul]
          by_cases hi : i₁ = i₂ <;> simp [hi]
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => by
            simp [K_enc, Ne.symm hγα]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      · have hne : (⟨α, i₁⟩ : BulkInIdx BulkIn) ≠ ⟨β, i₂⟩ := fun h => hαβ (congrArg Sigma.fst h)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun a _ => ?_
        by_cases hαγ : α = γ
        · subst hαγ; simp [K_enc, Ne.symm hαβ]
        · simp [K_enc, hαγ]
    let ℰ : CPTPMap (BulkInIdx BulkIn) A := CPTPMap.of_kraus_CPTPMap K_enc hK_enc
    have hℰ_apply : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        ℰ (algStateIn τ) = C.boundaryStateA τ := fun τ => by
      rw [hboundary_iso τ]
      apply MState.ext_m
      ext a₁ a₂
      rw [CPTPMap.mat_coe_eq_apply_mat]
      change (MatrixMap.of_kraus K_enc K_enc (algStateIn τ).m) a₁ a₂ =
        (W * (blockTensor τ).m * Wᴴ) a₁ a₂
      rw [MatrixMap.of_kraus_apply, Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, hbm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun r _ => ?_
      have hsq : ((Real.sqrt (lam α r) : ℝ) : ℂ) * star (((Real.sqrt (lam α r) : ℝ) : ℂ)) =
          ((lam α r : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt r.property.le]
      have hblock : ∀ (i₁ i₂ : BulkIn α),
          (algStateIn τ).m ⟨α, i₁⟩ ⟨α, i₂⟩ =
            (((sectorProb τ α : ℝ) : ℂ) * (sectorStateIn τ α).m i₁ i₂) := fun i₁ i₂ => by
        have h := congrFun₂ (congrArg HermitianMat.mat (algStateIn_eq_blockDiag τ)) ⟨α, i₁⟩ ⟨α, i₂⟩
        simpa only [blockDiagHerm, HermitianMat.mat_mk, blockDiagMat_same, HermitianMat.mat_smul,
          Matrix.smul_apply, smul_eq_mul] using h
      have hL1 : (∑ γ : Sector, ∑ i₂ : BulkIn γ,
            (∑ β : Sector, ∑ i₁ : BulkIn β,
              K_enc ⟨α, r⟩ a₁ ⟨β, i₁⟩ * (algStateIn τ).m ⟨β, i₁⟩ ⟨γ, i₂⟩) *
            star (K_enc ⟨α, r⟩ a₂ ⟨γ, i₂⟩)) =
          ∑ i₂ : BulkIn α,
            (∑ i₁ : BulkIn α,
              ((Real.sqrt (lam α r) : ℝ) : ℂ) * W a₁ ⟨⟨α, r⟩, i₁⟩ *
                (((sectorProb τ α : ℝ) : ℂ) * (sectorStateIn τ α).m i₁ i₂)) *
            (star ((Real.sqrt (lam α r) : ℝ) : ℂ) * star (W a₂ ⟨⟨α, r⟩, i₂⟩)) := by
        rw [Finset.sum_eq_single α]
        · refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_eq_single α]
          · simp only [K_enc, ↓reduceDIte, star_mul', hblock]
          · intro β _ hβα
            refine Finset.sum_eq_zero fun i₁ _ => by simp [K_enc, hβα]
          · intro hm; exact absurd (Finset.mem_univ α) hm
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun i₂ _ => by simp [K_enc, hγα]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      have hR1' : (∑ i₂ : BulkIn α,
            (∑ β : Sector, ∑ r' : A₂ β, ∑ i₁ : BulkIn β,
              W a₁ ⟨⟨β, r'⟩, i₁⟩ *
                blockDiagMat (fun p => (blockFamily τ p).mat) ⟨⟨β, r'⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩) *
            star (W a₂ ⟨⟨α, r⟩, i₂⟩)) =
          ∑ i₂ : BulkIn α,
            (∑ i₁ : BulkIn α,
              W a₁ ⟨⟨α, r⟩, i₁⟩ *
                (((lam α r * (sectorProb τ α : ℝ) : ℝ) : ℂ) * (sectorStateIn τ α).m i₁ i₂)) *
            star (W a₂ ⟨⟨α, r⟩, i₂⟩) := by
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        congr 1
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun i₁ _ => by rw [blockDiagMat_same]; rfl
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun i₁ _ => by
              have hne : (⟨α, r'⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨α, r⟩ := fun h => hr' (by cases h; rfl)
              rw [blockDiagMat_ne _ hne, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ r) hm
        · intro β _ hβα
          refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i₁ _ => by
            have hne : (⟨β, r'⟩ : Σ γ : Sector, A₂ γ) ≠ ⟨α, r⟩ :=
              fun h => hβα (congrArg Sigma.fst h)
            rw [blockDiagMat_ne _ hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      rw [hL1, hR1']
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Complex.ofReal_mul, ← hsq]
      ring
    let P_perp : Matrix A A ℂ := 1 - W * Wᴴ
    have hP_herm : P_perpᴴ = P_perp := by
      simp [P_perp, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hP_sq : P_perp * P_perp = P_perp := by
      simp only [P_perp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have hWW : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
        calc
          W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W * Wᴴ := by rw [hW, Matrix.mul_one]
      rw [hWW]
      ext a₁ a₂
      simp only [Matrix.sub_apply]
      ring
    let K_dec : (Σ α : Sector, A₂ α) ⊕ A → Matrix (BulkInIdx BulkIn) A ℂ
      | Sum.inl p => fun q a => if h : q.1 = p.1 then star (W a ⟨p, h ▸ q.2⟩) else 0
      | Sum.inr a₀ => fun q a => if q = x₀ then P_perp a₀ a else 0
    have hK_dec : ∑ k : (Σ α : Sector, A₂ α) ⊕ A, (K_dec k)ᴴ * K_dec k = 1 := by
      ext a₁ a₂
      rw [Matrix.sum_apply, Fintype.sum_sum_type]
      have h1 : (∑ p : Σ α : Sector, A₂ α, ((K_dec (Sum.inl p))ᴴ * K_dec (Sum.inl p)) a₁ a₂) =
          (W * Wᴴ) a₁ a₂ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single α]
        · refine Finset.sum_congr rfl fun i _ => by simp [K_dec]
        · intro β _ hβα
          refine Finset.sum_eq_zero fun i _ => by simp [K_dec, hβα]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      have h2 : (∑ a₀ : A, ((K_dec (Sum.inr a₀))ᴴ * K_dec (Sum.inr a₀)) a₁ a₂) =
          P_perp a₁ a₂ := by
        have hsq' : (P_perpᴴ * P_perp) a₁ a₂ = P_perp a₁ a₂ := by
          rw [hP_herm]
          exact congrFun₂ hP_sq a₁ a₂
        rw [← hsq']
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Finset.sum_eq_single x₀]
        · simp [K_dec]
        · intro q _ hq; simp [K_dec, hq]
        · intro hm; exact absurd (Finset.mem_univ x₀) hm
      rw [h1, h2]
      simp [P_perp]
    let ℛ : CPTPMap A (BulkInIdx BulkIn) := CPTPMap.of_kraus_CPTPMap K_dec hK_dec
    have hℛ_apply : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        ℛ (C.boundaryStateA τ) = algStateIn τ := fun τ => by
      rw [hboundary_iso τ]
      apply MState.ext_m
      ext ⟨α, i₁⟩ ⟨β, i₂⟩
      rw [CPTPMap.mat_coe_eq_apply_mat]
      change (MatrixMap.of_kraus K_dec K_dec (W * (blockTensor τ).m * Wᴴ)) ⟨α, i₁⟩ ⟨β, i₂⟩ =
        (algStateIn τ).m ⟨α, i₁⟩ ⟨β, i₂⟩
      rw [MatrixMap.of_kraus_apply, Matrix.sum_apply]
      rw [Fintype.sum_sum_type]
      have hPW : P_perp * W = 0 := by
        simp only [P_perp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one,
          sub_self]
      have hinr0 : ∑ a₀ : A,
          (K_dec (Sum.inr a₀) * (W * (blockTensor τ).m * Wᴴ) * (K_dec (Sum.inr a₀))ᴴ)
            ⟨α, i₁⟩ ⟨β, i₂⟩ = 0 := by
        refine Finset.sum_eq_zero fun a₀ _ => ?_
        have hKW : K_dec (Sum.inr a₀) * W = 0 := by
          ext q y
          rw [Matrix.mul_apply]
          simp only [K_dec, Matrix.zero_apply]
          by_cases hq : q = x₀
          · subst hq
            simp only [↓reduceIte]
            simpa only [Matrix.mul_apply, Matrix.zero_apply] using congrFun₂ hPW a₀ y
          · simp [hq]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKW, Matrix.zero_mul, Matrix.zero_mul,
          Matrix.zero_mul, Matrix.zero_apply]
      rw [hinr0, add_zero]
      have hK_W : ∀ (p : Σ γ : Sector, A₂ γ) (q : BulkInIdx BulkIn)
          (s : Σ p' : Σ γ : Sector, A₂ γ, BulkIn p'.1),
          (K_dec (Sum.inl p) * W) q s =
            if h : q.1 = p.1 then if ⟨p, h ▸ q.2⟩ = s then 1 else 0 else 0 := by
        intro p q s
        rw [Matrix.mul_apply]
        simp only [K_dec]
        by_cases hqp : q.1 = p.1
        · simp only [hqp, ↓reduceDIte]
          have hw := congrFun₂ hW ⟨p, hqp ▸ q.2⟩ s
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hw
        · simp [hqp]
      have hW_K : ∀ (p : Σ γ : Sector, A₂ γ) (s : Σ p' : Σ γ : Sector, A₂ γ, BulkIn p'.1)
          (q : BulkInIdx BulkIn),
          (Wᴴ * (K_dec (Sum.inl p))ᴴ) s q =
            if h : q.1 = p.1 then if s = ⟨p, h ▸ q.2⟩ then 1 else 0 else 0 := by
        intro p s q
        have h := congrArg star (hK_W p q s)
        have hct : star ((K_dec (Sum.inl p) * W) q s) = (Wᴴ * (K_dec (Sum.inl p))ᴴ) s q := by
          have hc := congrFun₂ (Matrix.conjTranspose_mul (K_dec (Sum.inl p)) W) s q
          simpa [Matrix.conjTranspose_apply] using hc
        rw [← hct, h]
        by_cases h1 : q.1 = p.1
        · by_cases h2 : s = ⟨p, h1 ▸ q.2⟩
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h2]
        · simp [h1]
      have hterm : ∀ p : Σ γ : Sector, A₂ γ,
          (K_dec (Sum.inl p) * (W * (blockTensor τ).m * Wᴴ) * (K_dec (Sum.inl p))ᴴ)
            ⟨α, i₁⟩ ⟨β, i₂⟩ =
          if h₁ : α = p.1 then
            if h₂ : β = p.1 then
              (blockTensor τ).m ⟨p, h₁ ▸ i₁⟩ ⟨p, h₂ ▸ i₂⟩
            else 0
          else 0 := by
        intro p
        have hassoc : K_dec (Sum.inl p) * (W * (blockTensor τ).m * Wᴴ) * (K_dec (Sum.inl p))ᴴ =
            ((K_dec (Sum.inl p) * W) * (blockTensor τ).m) * (Wᴴ * (K_dec (Sum.inl p))ᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, Matrix.mul_apply]
        by_cases h₁ : α = p.1
        · by_cases h₂ : β = p.1
          · simp only [h₁, h₂, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨p, h₂ ▸ i₂⟩]
            · rw [hW_K]
              simp only [h₂, ↓reduceDIte, ↓reduceIte, mul_one]
              rw [Matrix.mul_apply, Finset.sum_eq_single ⟨p, h₁ ▸ i₁⟩]
              · rw [hK_W]; simp only [h₁, ↓reduceDIte, ↓reduceIte, one_mul]
              · intro s _ hs
                rw [hK_W]; simp only [h₁, Ne.symm hs, ↓reduceDIte, ↓reduceIte, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro s _ hs; rw [hW_K]; simp only [h₂, hs, ↓reduceDIte, ↓reduceIte, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [h₁, h₂, ↓reduceDIte]
            refine Finset.sum_eq_zero fun s _ => by rw [hW_K]; simp only [h₂, ↓reduceDIte, mul_zero]
        · simp only [h₁, ↓reduceDIte]
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [Matrix.mul_apply]
          have h0 : ∑ s' : Σ p' : Σ γ : Sector, A₂ γ, BulkIn p'.1,
              (K_dec (Sum.inl p) * W) ⟨α, i₁⟩ s' * (blockTensor τ).m s' s = 0 :=
            Finset.sum_eq_zero fun s' _ => by rw [hK_W]; simp only [h₁, ↓reduceDIte, zero_mul]
          rw [h0, zero_mul]
      simp_rw [hterm]
      rw [Fintype.sum_sigma]
      by_cases hαβ : α = β
      · subst hαβ
        rw [Finset.sum_eq_single α]
        · simp only [↓reduceDIte]
          have hblock := congrFun₂ (congrArg HermitianMat.mat (algStateIn_eq_blockDiag τ))
            ⟨α, i₁⟩ ⟨α, i₂⟩
          simp only [blockDiagHerm, HermitianMat.mat_mk, blockDiagMat_same,
            HermitianMat.mat_smul, Matrix.smul_apply, smul_eq_mul] at hblock
          rw [show (algStateIn τ).m ⟨α, i₁⟩ ⟨α, i₂⟩ = (algStateIn τ).M.mat ⟨α, i₁⟩ ⟨α, i₂⟩ from rfl,
            hblock]
          have hsum_r : ∑ r : A₂ α, (blockTensor τ).m ⟨⟨α, r⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩ =
              (∑ r : A₂ α, ((lam α r : ℝ) : ℂ)) *
                (((sectorProb τ α : ℝ) : ℂ) * (sectorStateIn τ α).m i₁ i₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            change blockDiagMat (fun p => (blockFamily τ p).mat)
              ⟨⟨α, r⟩, i₁⟩ ⟨⟨α, r⟩, i₂⟩ = _
            rw [blockDiagMat_same]
            change ((lam α r * (sectorProb τ α : ℝ) : ℝ) : ℂ) * (sectorStateIn τ α).m i₁ i₂ = _
            rw [Complex.ofReal_mul]
            ring
          rw [hsum_r]
          have hsum1 : (∑ r : A₂ α, ((lam α r : ℝ) : ℂ)) = 1 := by exact_mod_cast hlam_sum α
          rw [hsum1, one_mul]
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hγα]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      · have h0 : (algStateIn τ).m ⟨α, i₁⟩ ⟨β, i₂⟩ = 0 := by
          change algMatIn τ ⟨α, i₁⟩ ⟨β, i₂⟩ = 0
          simp [algMatIn, hαβ]
        rw [h0]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun r _ => ?_
        by_cases hαγ : α = γ
        · subst hαγ; simp [Ne.symm hαβ]
        · simp [hαγ]
    apply le_antisymm
    · rw [← hℰ_apply ρ, ← hℰ_apply σ]
      exact qRelativeEnt_DPI ℰ (algStateIn ρ) (algStateIn σ)
    · rw [← hℛ_apply ρ, ← hℛ_apply σ]
      exact qRelativeEnt_DPI ℛ (C.boundaryStateA ρ) (C.boundaryStateA σ)

private theorem hermitian_eq_zero_of_exp_val_zero {d : Type*} [Fintype d] [DecidableEq d]
    (D : HermitianMat d ℂ) (h0 : ∀ ρ : MState d, ρ.exp_val D = 0) : D = 0 := by
  have hev0 : ∀ k : d, D.H.eigenvalues k = 0 := fun k => by
    let ψ : Ket d := ⟨(D.H.eigenvectorBasis k).ofLp, by
      have h1 := D.H.eigenvectorBasis.orthonormal.1 k
      rw [← EuclideanSpace.norm_sq_eq, h1]; norm_num⟩
    have hexp := h0 (MState.pure ψ)
    have hval : (MState.pure ψ).exp_val D = D.H.eigenvalues k := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
      have htr : ((MState.pure ψ).m * D.mat).trace =
          star ψ.vec ⬝ᵥ D.mat.mulVec ψ.vec := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, Ket.apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [htr, show D.mat.mulVec ψ.vec = (D.H.eigenvalues k : ℂ) • ψ.vec from
        D.H.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
      have hnorm : star ψ.vec ⬝ᵥ ψ.vec = 1 := by
        have h1 := ψ.normalized'
        have hterm : ∀ x : d, star (ψ.vec x) * ψ.vec x = ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [dotProduct, Pi.star_apply, hterm]
        exact_mod_cast h1
      rw [hnorm, mul_one, Complex.ofReal_re]
    linarith
  apply HermitianMat.ext
  have hspec : D.mat = D.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun k => (D.H.eigenvalues k : ℂ)) * D.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      D.H.spectral_theorem
  rw [hspec]
  simp [hev0]

theorem sectorAreaCoeff_eq_of_basis [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (hrec : C.HasComplementaryRecovery)
    (α : Sector) (i : BulkIn α) (j : BulkOut α) :
    Sᵥₙ (C.sectorBasisStateA α i j) = C.sectorAreaCoeff α ∧
    Sᵥₙ (C.boundaryStateAbar (MState.pure (Ket.basis ⟨α, (i, j)⟩))) = C.sectorAreaCoeff α := by
  have hfwdA := (complementaryRecovery_forward_A C hrec).1
  have hS_in :
      Sᵥₙ (algStateIn (MState.pure (Ket.basis (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut)))) = 0 := by
    have halg : algStateIn (MState.pure (Ket.basis (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut))) =
        MState.pure (Ket.basis (⟨α, i⟩ : BulkInIdx BulkIn)) := by
      apply MState.ext_m
      ext ⟨β, i₁⟩ ⟨γ, i₂⟩
      rw [MState.m, algStateIn, HermitianMat.mat_mk]
      by_cases hβγ : β = γ
      · subst hβγ
        simp only [algMatIn, ↓reduceDIte, MState.pure_apply, Ket.basis, Ket.apply]
        by_cases hαβ : α = β
        · subst hαβ
          rw [Finset.sum_eq_single j]
          · by_cases hi1 : i = i₁
            · subst hi1
              by_cases hi2 : i = i₂
              · subst hi2; simp
              · have hne2 : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨α, (i₂, j)⟩ :=
                  fun h => hi2 (by cases h; rfl)
                have hne2' : (⟨α, i⟩ : BulkInIdx BulkIn) ≠ ⟨α, i₂⟩ :=
                  fun h => hi2 (by cases h; rfl)
                simp only [hne2, hne2', ↓reduceIte, star_zero, mul_zero]
            · have hne1 : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨α, (i₁, j)⟩ :=
                fun h => hi1 (by cases h; rfl)
              have hne1' : (⟨α, i⟩ : BulkInIdx BulkIn) ≠ ⟨α, i₁⟩ :=
                fun h => hi1 (by cases h; rfl)
              simp only [hne1, hne1', ↓reduceIte, zero_mul]
          · intro l _ hl
            have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨α, (i₁, l)⟩ :=
              fun h => hl (by cases h; rfl)
            simp only [hne, ↓reduceIte, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · have hne1 : (⟨α, i⟩ : BulkInIdx BulkIn) ≠ ⟨β, i₁⟩ :=
            fun h => hαβ (congrArg Sigma.fst h)
          simp only [hne1, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun l _ => by
            have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨β, (i₁, l)⟩ :=
              fun h => hαβ (congrArg Sigma.fst h)
            simp only [hne, ↓reduceIte, zero_mul]
      · simp only [algMatIn, hβγ, ↓reduceDIte, MState.pure_apply, Ket.basis, Ket.apply]
        by_cases h1 : (⟨α, i⟩ : BulkInIdx BulkIn) = ⟨β, i₁⟩
        · have h2 : (⟨α, i⟩ : BulkInIdx BulkIn) ≠ ⟨γ, i₂⟩ := fun h2 =>
            hβγ ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
          split_ifs
          all_goals first | contradiction | simp
        · simp only [h1, ↓reduceIte, zero_mul]
    rw [halg, Sᵥₙ_of_pure_zero]
  have hexp :
      (MState.pure (Ket.basis (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut))).exp_val C.areaOperator =
      C.sectorAreaCoeff α := by
    rw [SubalgebraCode.areaOperator, exp_val_centerHerm]
    rw [Finset.sum_eq_single α]
    · have hp :
          (sectorProb (MState.pure (Ket.basis (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut))) α : ℝ) =
            1 := by
        simp only [sectorProb, ProbDistribution.mk'_coe, Fintype.sum_prod_type,
          MState.pure_apply, Ket.basis, Ket.apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl
            have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨α, (i, l)⟩ :=
              fun h => hl (by cases h; rfl)
            simp only [hne, ↓reduceIte, zero_mul, Complex.zero_re]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun l _ => by
            have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨α, (i', l)⟩ :=
              fun h => hi' (by cases h; rfl)
            simp only [hne, ↓reduceIte, zero_mul, Complex.zero_re]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hp, one_mul]
    · intro β _ hβα
      have hp0 :
          (sectorProb (MState.pure (Ket.basis (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut))) β : ℝ) =
            0 := by
        simp only [sectorProb, ProbDistribution.mk'_coe, MState.pure_apply, Ket.basis, Ket.apply]
        refine Finset.sum_eq_zero fun p _ => by
          have hne : (⟨α, (i, j)⟩ : CodeIdx BulkIn BulkOut) ≠ ⟨β, p⟩ :=
            fun h => hβα (congrArg Sigma.fst h).symm
          simp only [hne, ↓reduceIte, zero_mul, Complex.zero_re]
      rw [hp0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ α) hm
  have hA : Sᵥₙ (C.sectorBasisStateA α i j) = C.sectorAreaCoeff α := by
    rw [SubalgebraCode.sectorBasisStateA, hfwdA, hexp, hS_in, add_zero]
  refine ⟨hA, ?_⟩
  rw [← hA]
  unfold SubalgebraCode.sectorBasisStateA SubalgebraCode.boundaryStateA
    SubalgebraCode.boundaryStateAbar
  rw [pure_encode_eq_pure_ket C ⟨α, (i, j)⟩]
  exact Sᵥₙ_of_partial_eq _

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
  have hfwdA := complementaryRecovery_forward_A C hrec
  have hfwdAbar := complementaryRecovery_forward_A (swapCode C)
    ((swapCode_hasComplementaryRecovery_iff C).mpr hrec)
  have hcenter : IsInCenter C.areaOperator.mat :=
    ⟨fun α => (C.sectorAreaCoeff α : ℂ), rfl⟩
  have hnn : 0 ≤ C.areaOperator := by
    rw [HermitianMat.zero_le_iff, SubalgebraCode.areaOperator, centerHerm,
      HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro x
    exact Complex.zero_le_real.mpr (Sᵥₙ_nonneg (C.sectorAncillaA x.1))
  have hRT_Abar : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateAbar ρ) = ρ.exp_val C.areaOperator + Sᵥₙ (algStateOut ρ) := by
    intro ρ
    rw [← swapCode_boundaryStateA C ρ, hfwdAbar.1 (swapState ρ), swapCode_algStateIn ρ]
    congr 1
    rw [SubalgebraCode.areaOperator, SubalgebraCode.areaOperator,
      exp_val_centerHerm, exp_val_centerHerm, swapCode_sectorProb]
    refine Finset.sum_congr rfl fun α _ => by rw [swapCode_sectorAreaCoeff]
  have hRT_exp : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) =
        (∑ α : Sector, (sectorProb ρ α : ℝ) * C.sectorAreaCoeff α) +
          Hₛ (sectorProb ρ) +
          ∑ α : Sector, (sectorProb ρ α : ℝ) * Sᵥₙ (sectorStateIn ρ α) := by
    intro ρ
    rw [hfwdA.1 ρ, SubalgebraCode.areaOperator, exp_val_centerHerm,
      algebraicEntropyIn_eq_shannon_add_avg, add_assoc]
  have hJLMS : C.HasRelativeEntropyEquality := by
    refine ⟨hfwdA.2, fun ρ σ => ?_⟩
    rw [← swapCode_boundaryStateA C ρ, ← swapCode_boundaryStateA C σ,
      ← swapCode_algStateIn ρ, ← swapCode_algStateIn σ]
    exact hfwdAbar.2 (swapState ρ) (swapState σ)
  have huniq : ∀ L' : HermitianMat (CodeIdx BulkIn BulkOut) ℂ,
      (∀ ρ : MState (CodeIdx BulkIn BulkOut),
        Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L' + Sᵥₙ (algStateIn ρ)) →
      L' = C.areaOperator := by
    intro L' hL'
    have hdiff : L' - C.areaOperator = 0 := by
      refine hermitian_eq_zero_of_exp_val_zero (L' - C.areaOperator) fun ρ => ?_
      have h1 := hfwdA.1 ρ
      have h2 := hL' ρ
      rw [MState.exp_val, HermitianMat.inner_sub_left]
      change ρ.exp_val L' - ρ.exp_val C.areaOperator = 0
      linarith
    exact sub_eq_zero.mp hdiff
  exact ⟨hcenter, hnn, hfwdA.1, hRT_Abar, hRT_exp, hJLMS, huniq⟩

private theorem relative_inner_le_chi2 {d : Type*} [Fintype d] [DecidableEq d]
    (τ σ : MState d) (hker : σ.M.ker ≤ τ.M.ker) :
    ⟪τ.M, τ.M.log - σ.M.log⟫ ≤ ⟪τ.M ^ 2, σ.M.cfc Inv.inv⟫ - 1 := by
  let WU : 𝐔[d] := star τ.M.H.eigenvectorUnitary * σ.M.H.eigenvectorUnitary
  have hWU : WU.val = τ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have h1 : (1 : ℝ) = ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * τ.M.H.eigenvalues i := by
    simp_rw [← Finset.sum_mul, hrow, one_mul]
    rw [HermitianMat.sum_eigenvalues_eq_trace, τ.tr]
  have hchi : ⟪τ.M ^ 2, σ.M.cfc Inv.inv⟫ =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (τ.M.H.eigenvalues i ^ 2 * (σ.M.H.eigenvalues j)⁻¹) := by
    rw [HermitianMat.inner_eq_re_trace]
    let Uτ := τ.M.H.eigenvectorUnitary.val
    let Uσ := σ.M.H.eigenvectorUnitary.val
    have hsτ : (τ.M ^ 2).mat =
        Uτ * Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uτᴴ := by
      have hsq : (τ.M ^ 2).mat = τ.m * τ.m := by rw [HermitianMat.mat_pow, pow_two]
      have hsp : τ.m = Uτ * Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) * Uτᴴ := by
        simpa [Uτ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using τ.M.H.spectral_theorem
      rw [hsq, hsp]
      calc
        Uτ * Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) * Uτᴴ *
            (Uτ * Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) * Uτᴴ)
          = Uτ * Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) * (Uτᴴ * Uτ) *
              Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) * Uτᴴ := by
            simp only [Matrix.mul_assoc]
        _ = Uτ * (Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (τ.M.H.eigenvalues i : ℂ))) * Uτᴴ := by
            rw [unitary_ct_mul τ.M.H.eigenvectorUnitary, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1
            funext i
            rw [← pow_two, Complex.ofReal_pow]
    have hsσ : (σ.M.cfc Inv.inv).mat = Uσ *
        Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * Uσᴴ :=
      HermitianMat.cfc_mat_eq σ.M Inv.inv
    have hW' : WU.valᴴ = Uσᴴ * Uτ := by
      rw [hWU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have htr : ((τ.M ^ 2).mat * (σ.M.cfc Inv.inv).mat).trace =
        (Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * WU.val *
          Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * WU.valᴴ).trace := by
      rw [hsτ, hsσ]
      have hassoc : (Uτ * Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uτᴴ) *
          (Uσ * Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * Uσᴴ) =
          Uτ * (Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * (Uτᴴ * Uσ) *
            Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * Uσᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have h2' : Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * (Uτᴴ * Uσ) *
            Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * Uσᴴ * Uτ =
          Matrix.diagonal (fun i => ((τ.M.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * WU.val *
            Matrix.diagonal (fun j => (((σ.M.H.eigenvalues j)⁻¹ : ℝ) : ℂ)) * WU.valᴴ := by
        rw [hW', hWU]; simp only [Uτ, Uσ, Matrix.mul_assoc]
      rw [h2']
    rw [htr, trace_diag_mul_diag_conj WU.val (fun i => τ.M.H.eigenvalues i ^ 2)
      (fun j => (σ.M.H.eigenvalues j)⁻¹)]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [relative_inner_eq_sum, hchi, h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← hWU, ← mul_sub]
  by_cases hW0 : WU.val i j = 0
  · simp [hW0]
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases hai : τ.M.H.eigenvalues i = 0
    · simp [hai]
    · have hapos : 0 < τ.M.H.eigenvalues i :=
        lt_of_le_of_ne (τ.psd.eigenvalues_nonneg i) (Ne.symm hai)
      have hbj : σ.M.H.eigenvalues j ≠ 0 := fun hz =>
        hW0 (hWU ▸ overlap_eq_zero_of_ker_le hker hai hz)
      have hbpos : 0 < σ.M.H.eigenvalues j :=
        lt_of_le_of_ne (σ.psd.eigenvalues_nonneg j) (Ne.symm hbj)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
      rw [Real.log_div hapos.ne' hbpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
      have hring : τ.M.H.eigenvalues i * (τ.M.H.eigenvalues i / σ.M.H.eigenvalues j - 1) =
          τ.M.H.eigenvalues i ^ 2 * (σ.M.H.eigenvalues j)⁻¹ - τ.M.H.eigenvalues i := by
        rw [div_eq_mul_inv]; ring
      linarith

private theorem relative_inner_mix_le_sq {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) (p : Prob) :
    ⟪(MState.mix p ρ σ).M, (MState.mix p ρ σ).M.log - σ.M.log⟫ ≤
      (p : ℝ) ^ 2 * ⟪(ρ.M - σ.M) ^ 2, σ.M.cfc Inv.inv⟫ := by
  have hker_mix : σ.M.ker ≤ (MState.mix p ρ σ).M.ker := by
    intro v hv
    have hvρ := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (hker hv)
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    change ((p : ℝ) • ρ.M + (1 - (p : ℝ)) • σ.M).mat.mulVec v.ofLp = 0
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvρ, hv,
      smul_zero, smul_zero, add_zero]
  have hle := relative_inner_le_chi2 (MState.mix p ρ σ) σ hker_mix
  refine hle.trans_eq ?_
  let Δ : HermitianMat d ℂ := ρ.M - σ.M
  let σInv : HermitianMat d ℂ := σ.M.cfc Inv.inv
  have hmixM : (MState.mix p ρ σ).M = σ.M + (p : ℝ) • Δ := by
    apply HermitianMat.ext
    change ((p : ℝ) : ℂ) • ρ.m + ((1 - (p : ℝ) : ℝ) : ℂ) • σ.m =
      σ.m + ((p : ℝ) : ℂ) • (ρ.m - σ.m)
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hmul_inv : σ.m * σInv.mat = σ.M.supportProj.mat := by
    have h1 : σ.m = (σ.M.cfc id).mat := by rw [HermitianMat.cfc_id]
    rw [h1]
    change (σ.M.cfc id).mat * (σ.M.cfc Inv.inv).mat = σ.M.supportProj.mat
    rw [← HermitianMat.mat_cfc_mul_apply, HermitianMat.supportProj_eq_cfc]
    congr 1
    apply HermitianMat.ext
    simp only [HermitianMat.cfc_mat_eq]
    congr 2; congr 1
    funext i
    by_cases h0 : σ.M.H.eigenvalues i = 0
    · simp [h0]
    · simp [h0]
  have hinv_mul : σInv.mat * σ.m = σ.M.supportProj.mat := by
    have h1 := congrArg Matrix.conjTranspose hmul_inv
    simpa only [Matrix.conjTranspose_mul, σ.Hermitian.eq, σInv.H.eq, σ.M.supportProj.H.eq] using h1
  have htr1 : (σ.m * σ.m * σInv.mat).trace.re = 1 := by
    rw [Matrix.mul_assoc, hmul_inv]
    exact (HermitianMat.inner_eq_re_trace σ.M σ.M.supportProj).symm.trans
      ((HermitianMat.inner_supportProj_self σ.M).trans σ.tr)
  have htrΔ : (Δ.mat * σ.M.supportProj.mat).trace.re = 0 := by
    have h1 : (Δ.mat * σ.M.supportProj.mat).trace.re = ⟪Δ, σ.M.supportProj⟫ :=
      (HermitianMat.inner_eq_re_trace Δ σ.M.supportProj).symm
    rw [h1, HermitianMat.inner_sub_right, HermitianMat.inner_supportProj_of_ker_le hker,
      HermitianMat.inner_supportProj_self σ.M, ρ.tr, σ.tr, sub_self]
  have htr_cross1 : (σ.m * Δ.mat * σInv.mat).trace.re = 0 := by
    rw [Matrix.trace_mul_cycle, hinv_mul, Matrix.trace_mul_comm]
    exact htrΔ
  have htr_cross2 : (Δ.mat * σ.m * σInv.mat).trace.re = 0 := by
    rw [Matrix.mul_assoc, hmul_inv]
    exact htrΔ
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, hmixM,
    HermitianMat.mat_pow, HermitianMat.mat_pow, pow_two, pow_two,
    HermitianMat.mat_add, HermitianMat.mat_smul]
  have hexp : (σ.m + ((p : ℝ) : ℂ) • Δ.mat) * (σ.m + ((p : ℝ) : ℂ) • Δ.mat) * σInv.mat =
      σ.m * σ.m * σInv.mat + ((p : ℝ) : ℂ) • (σ.m * Δ.mat * σInv.mat) +
      ((p : ℝ) : ℂ) • (Δ.mat * σ.m * σInv.mat) +
      (((p : ℝ) ^ 2 : ℝ) : ℂ) • (Δ.mat * Δ.mat * σInv.mat) := by
    calc
      (σ.m + ((p : ℝ) : ℂ) • Δ.mat) * (σ.m + ((p : ℝ) : ℂ) • Δ.mat) * σInv.mat
        = (σ.m * (σ.m + ((p : ℝ) : ℂ) • Δ.mat) +
            ((p : ℝ) : ℂ) • Δ.mat * (σ.m + ((p : ℝ) : ℂ) • Δ.mat)) * σInv.mat := by
          rw [Matrix.add_mul]
      _ = (σ.m * σ.m + ((p : ℝ) : ℂ) • (σ.m * Δ.mat) +
            (((p : ℝ) : ℂ) • (Δ.mat * σ.m) +
              (((p : ℝ) ^ 2 : ℝ) : ℂ) • (Δ.mat * Δ.mat))) * σInv.mat := by
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← pow_two (p : ℝ)]
      _ = σ.m * σ.m * σInv.mat + ((p : ℝ) : ℂ) • (σ.m * Δ.mat * σInv.mat) +
            (((p : ℝ) : ℂ) • (Δ.mat * σ.m * σInv.mat) +
              (((p : ℝ) ^ 2 : ℝ) : ℂ) • (Δ.mat * Δ.mat * σInv.mat)) := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by rw [← add_assoc]
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr1, htr_cross1, htr_cross2,
    mul_zero, add_zero]
  change 1 + (p : ℝ) ^ 2 * (Δ.mat * Δ.mat * σInv.mat).trace.re - 1 =
    (p : ℝ) * (p : ℝ) * ((Δ.mat ^ 2) * σInv.mat).trace.re
  rw [pow_two Δ.mat]
  ring

private theorem eq_of_abs_le_mul_pos {r M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → |r| ≤ t * M) : r = 0 := by
  by_contra hr
  have hrpos : 0 < |r| := abs_pos.mpr hr
  let t : ℝ := min 1 (|r| / (2 * (M + 1)))
  have htpos : 0 < t := lt_min zero_lt_one (div_pos hrpos (by linarith))
  have htle1 : t ≤ 1 := min_le_left _ _
  have htle2 : t ≤ |r| / (2 * (M + 1)) := min_le_right _ _
  have hbound := h t htpos htle1
  have hstep : t * M ≤ |r| / 2 := by
    calc
      t * M ≤ (|r| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right htle2 hM
      _ = (|r| / 2) * (M / (M + 1)) := by
          have hpos : M + 1 ≠ 0 := by linarith
          field_simp [hpos]
      _ ≤ (|r| / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
      _ = |r| / 2 := mul_one _
  linarith

private theorem posDef_ker_le_boundaryStateA (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) (hσ : σ.M.mat.PosDef) :
    (C.boundaryStateA σ).M.ker ≤ (C.boundaryStateA ρ).M.ker := by
  have hne : Nonempty (CodeIdx BulkIn BulkOut) := σ.nonempty
  have hmin_pos : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ σ.M.H.eigenvalues i := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ σ.M.H.eigenvalues
      Finset.univ_nonempty
    exact ⟨σ.M.H.eigenvalues i₀, hσ.eigenvalues_pos i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨c, hcpos, hcle⟩ := hmin_pos
  have hle_code : ρ.M ≤ c⁻¹ • σ.M := by
    have hcσ : c • (1 : HermitianMat (CodeIdx BulkIn BulkOut) ℂ) ≤ σ.M := by
      rw [HermitianMat.le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
      let U := σ.M.H.eigenvectorUnitary.val
      have hsp : σ.m = U * Matrix.diagonal (fun i => (σ.M.H.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using σ.M.H.spectral_theorem
      have hdiag_c : Matrix.diagonal (fun _ : CodeIdx BulkIn BulkOut => (c : ℂ)) = (c : ℂ) • 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h1 : ((c : ℂ) • (1 : Matrix (CodeIdx BulkIn BulkOut) (CodeIdx BulkIn BulkOut) ℂ)) =
          U * Matrix.diagonal (fun _ => (c : ℂ)) * Uᴴ := by
        rw [hdiag_c, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          unitary_mul_ct σ.M.H.eigenvectorUnitary]
      have hdiff : σ.m - (c : ℂ) • 1 =
          U * Matrix.diagonal (fun i => ((σ.M.H.eigenvalues i - c : ℝ) : ℂ)) * Uᴴ := by
        rw [hsp, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_sub]
        · simp [hij]
      rw [hdiff]
      have hdiag : (Matrix.diagonal (fun i => ((σ.M.H.eigenvalues i - c : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hcle i))
      exact hdiag.mul_mul_conjTranspose_same U
    have h1le : (1 : HermitianMat (CodeIdx BulkIn BulkOut) ℂ) ≤ c⁻¹ • σ.M := by
      rw [HermitianMat.le_iff] at hcσ ⊢
      have hmul := hcσ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hcpos.le))
      rw [HermitianMat.mat_smul, HermitianMat.mat_one] at hmul
      have heq : ((c⁻¹ : ℝ) : ℂ) • (σ.M.mat - ((c : ℝ) : ℂ) • 1) =
          (c⁻¹ • σ.M).mat - (1 : HermitianMat (CodeIdx BulkIn BulkOut) ℂ).mat := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne',
          Complex.ofReal_one, one_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
      rwa [heq] at hmul
    exact ρ.le_one.trans h1le
  have hle_A : (C.boundaryStateA ρ).M ≤ c⁻¹ • (C.boundaryStateA σ).M := by
    rw [HermitianMat.le_iff] at hle_code ⊢
    have hdiff : (c⁻¹ • (C.boundaryStateA σ).M).mat - (C.boundaryStateA ρ).M.mat =
        (C.V * ((c⁻¹ • σ.M).mat - ρ.M.mat) * C.Vᴴ).traceRight := by
      ext a₁ a₂
      simp only [HermitianMat.mat_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        SubalgebraCode.boundaryStateA, SubalgebraCode.encode, MState.traceRight_M,
        HermitianMat.traceRight_mat, MState.conj_isometry, HermitianMat.conj_apply_mat,
        Matrix.traceRight_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hdiff]
    exact (hle_code.mul_mul_conjTranspose_same C.V).traceRight
  intro v hv
  rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
  have hquad0 : star v.ofLp ⬝ᵥ (C.boundaryStateA ρ).m.mulVec v.ofLp = 0 := by
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (C.boundaryStateA ρ).psd).2 v.ofLp
    have hle_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (HermitianMat.le_iff.mp hle_A)).2 v.ofLp
    simp only [HermitianMat.mat_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, dotProduct_zero, mul_zero,
      zero_sub, neg_nonneg] at hle_q
    exact le_antisymm hle_q hnn
  have hsqrt : (((C.boundaryStateA ρ).M.sqrt).mat.mulVec v.ofLp) = 0 := by
    have hsq := (C.boundaryStateA ρ).M.sqrt_sq (C.boundaryStateA ρ).nonneg
    have hdot : star (((C.boundaryStateA ρ).M.sqrt).mat.mulVec v.ofLp) ⬝ᵥ
        ((C.boundaryStateA ρ).M.sqrt).mat.mulVec v.ofLp = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (C.boundaryStateA ρ).M.sqrt.H.eq,
        Matrix.mulVec_mulVec]
      have hm : (C.boundaryStateA ρ).M.sqrt.mat * (C.boundaryStateA ρ).M.sqrt.mat =
          (C.boundaryStateA ρ).m := by
        have := congrArg HermitianMat.mat hsq
        rwa [HermitianMat.mat_pow, pow_two] at this
      rw [hm]
      exact hquad0
    have h0 : inner ℂ (WithLp.toLp 2 (((C.boundaryStateA ρ).M.sqrt).mat.mulVec v.ofLp))
        (WithLp.toLp 2 (((C.boundaryStateA ρ).M.sqrt).mat.mulVec v.ofLp)) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hdot
    exact congrArg WithLp.ofLp (inner_self_eq_zero.mp h0)
  have hm : (C.boundaryStateA ρ).M.mat =
      (C.boundaryStateA ρ).M.sqrt.mat * (C.boundaryStateA ρ).M.sqrt.mat := by
    have := congrArg HermitianMat.mat ((C.boundaryStateA ρ).M.sqrt_sq (C.boundaryStateA ρ).nonneg)
    rw [HermitianMat.mat_pow, pow_two] at this
    exact this.symm
  rw [hm, ← Matrix.mulVec_mulVec, hsqrt, Matrix.mulVec_zero]

private theorem ent_mix_sub_eq {d : Type*} [Fintype d] [DecidableEq d]
    (τ₁ τ₂ : MState d) (p : Prob) :
    Sᵥₙ (MState.mix p τ₁ τ₂) - Sᵥₙ τ₂ =
      -(p : ℝ) * ⟪τ₁.M - τ₂.M, τ₂.M.log⟫ -
        ⟪(MState.mix p τ₁ τ₂).M, (MState.mix p τ₁ τ₂).M.log - τ₂.M.log⟫ := by
  rw [Sᵥₙ_eq_neg_trace_log, Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm τ₂.M.log τ₂.M,
    HermitianMat.inner_comm (MState.mix p τ₁ τ₂).M.log (MState.mix p τ₁ τ₂).M,
    HermitianMat.inner_sub_left]
  have hmix_sub : (MState.mix p τ₁ τ₂).M - τ₂.M = (p : ℝ) • (τ₁.M - τ₂.M) := by
    apply HermitianMat.ext
    change ((p : ℝ) : ℂ) • τ₁.m + ((1 - (p : ℝ) : ℝ) : ℂ) • τ₂.m - τ₂.m =
      ((p : ℝ) : ℂ) • (τ₁.m - τ₂.m)
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h1 : ⟪(MState.mix p τ₁ τ₂).M, τ₂.M.log⟫ - ⟪τ₂.M, τ₂.M.log⟫ =
      (p : ℝ) * ⟪τ₁.M - τ₂.M, τ₂.M.log⟫ := by
    rw [← HermitianMat.inner_sub_right, hmix_sub, HermitianMat.inner_smul_left]
  linarith

private theorem rt_A_implies_fullRank_relativeEnt_A [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (L : HermitianMat (CodeIdx BulkIn BulkOut) ℂ)
    (hA : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L + Sᵥₙ (algStateIn ρ))
    (ρ σ : MState (CodeIdx BulkIn BulkOut)) (hσ : σ.M.mat.PosDef) :
    qRelativeEnt (C.boundaryStateA ρ) (C.boundaryStateA σ) =
      qRelativeEnt (algStateIn ρ) (algStateIn σ) := by
  have hkerA : (C.boundaryStateA σ).M.ker ≤ (C.boundaryStateA ρ).M.ker :=
    posDef_ker_le_boundaryStateA C ρ σ hσ
  have hkerIn : (algStateIn σ).M.ker ≤ (algStateIn ρ).M.ker := by
    have hpd : (algStateIn σ).m.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(algStateIn σ).Hermitian, fun x hx => ?_⟩
      have hex : ∃ p : BulkInIdx BulkIn, x p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨⟨α₀, i₀⟩, hxi₀⟩ := hex
      let j₀ : BulkOut α₀ := Classical.arbitrary (BulkOut α₀)
      let y : CodeIdx BulkIn BulkOut → ℂ := fun c =>
        if h : c.1 = α₀ then if c.2.2 = h.symm ▸ j₀ then x ⟨c.1, c.2.1⟩ else 0 else 0
      have hy0 : y ≠ 0 := by
        intro h0
        have hc := congrFun h0 ⟨α₀, (i₀, j₀)⟩
        simp only [y, ↓reduceDIte, ↓reduceIte, Pi.zero_apply] at hc
        exact hxi₀ hc
      have hpos_y : 0 < star y ⬝ᵥ σ.m.mulVec y := posDef_dot_pos hσ hy0
      have hquad : star x ⬝ᵥ (algStateIn σ).m.mulVec x =
          ∑ p : Σ α : Sector, BulkOut α,
            star (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
              else 0) ⬝ᵥ
            σ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
              if h : c.1 = p.1 then
                if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
              else 0) := by
        change star x ⬝ᵥ (algMatIn σ).mulVec x = _
        have hlhs : star x ⬝ᵥ (algMatIn σ).mulVec x =
            ∑ α : Sector, ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
              star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma,
            algMatIn, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hstep : ∑ i : BulkIn α, ∑ β : Sector, ∑ i' : BulkIn β,
              star (x ⟨α, i⟩) * ((if h : α = β then
                ∑ j : BulkOut α, σ.m ⟨α, (i, j)⟩ ⟨α, (h.symm ▸ i', j)⟩
              else 0) * x ⟨β, i'⟩) =
              ∑ i : BulkIn α, ∑ i' : BulkIn α, ∑ j : BulkOut α,
                star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single α]
            · refine Finset.sum_congr rfl fun i' _ => ?_
              simp only [↓reduceDIte, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            · intro β _ hβα
              refine Finset.sum_eq_zero fun i' _ => by simp [Ne.symm hβα]
            · intro hm; exact absurd (Finset.mem_univ α) hm
          rw [hstep]
          calc
            ∑ i : BulkIn α, ∑ i' : BulkIn α, ∑ j : BulkOut α,
                star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩
              = ∑ i : BulkIn α, ∑ j : BulkOut α, ∑ i' : BulkIn α,
                  star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
                  star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ :=
                Finset.sum_comm
        have hrhs : (∑ p : Σ α : Sector, BulkOut α,
              star (fun c : CodeIdx BulkIn BulkOut =>
                if h : c.1 = p.1 then
                  if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
                else 0) ⬝ᵥ
              σ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
                if h : c.1 = p.1 then
                  if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
                else 0)) =
            ∑ α : Sector, ∑ j : BulkOut α, ∑ i : BulkIn α, ∑ i' : BulkIn α,
              star (x ⟨α, i⟩) * σ.m ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * x ⟨α, i'⟩ := by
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
                · intro hm; exact absurd (Finset.mem_univ j) hm
              · intro β _ hβα
                refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => by simp [hβα]
              · intro hm; exact absurd (Finset.mem_univ α) hm
            · intro j' _ hj'j; simp [hj'j]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          · intro β _ hβα
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j' _ => by simp [hβα]
          · intro hm; exact absurd (Finset.mem_univ α) hm
        exact hlhs.trans hrhs.symm
      rw [hquad]
      have hle := Finset.single_le_sum
        (f := fun p : Σ α : Sector, BulkOut α =>
          star (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
            else 0) ⬝ᵥ
          σ.m.mulVec (fun c : CodeIdx BulkIn BulkOut =>
            if h : c.1 = p.1 then
              if c.2.2 = h.symm ▸ p.2 then x ⟨c.1, c.2.1⟩ else 0
            else 0))
        (fun p _ => posSemidef_dot_nonneg hσ.posSemidef _)
        (Finset.mem_univ (⟨α₀, j₀⟩ : Σ α : Sector, BulkOut α))
      exact lt_of_lt_of_le hpos_y hle
    have := HermitianMat.nonSingular_of_posDef hpd
    rw [HermitianMat.nonSingular_ker_bot]
    exact bot_le
  unfold qRelativeEnt
  classical
  simp only [hkerA, hkerIn, ↓reduceIte]
  congr 1
  have hlin_A : ∀ p : Prob, C.boundaryStateA (MState.mix p ρ σ) =
      MState.mix p (C.boundaryStateA ρ) (C.boundaryStateA σ) := fun p => by
    apply MState.ext_m
    ext a₁ a₂
    simp only [SubalgebraCode.boundaryStateA, SubalgebraCode.encode, MState.m, MState.traceRight_M,
      HermitianMat.traceRight_mat, MState.conj_isometry, HermitianMat.conj_apply_mat,
      MState.mix, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.traceRight_apply,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin_In : ∀ p : Prob, algStateIn (MState.mix p ρ σ) =
      MState.mix p (algStateIn ρ) (algStateIn σ) := fun p => by
    apply MState.ext_m
    ext ⟨α, i₁⟩ ⟨β, i₂⟩
    change algMatIn (MState.mix p ρ σ) ⟨α, i₁⟩ ⟨β, i₂⟩ =
      ((p : ℝ) : ℂ) * algMatIn ρ ⟨α, i₁⟩ ⟨β, i₂⟩ +
        ((1 - (p : ℝ) : ℝ) : ℂ) * algMatIn σ ⟨α, i₁⟩ ⟨β, i₂⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [algMatIn, ↓reduceDIte, MState.mix, MState.m, HermitianMat.mat_add,
        HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    · simp [algMatIn, hαβ]
  have hlin_L : ∀ p : Prob, (MState.mix p ρ σ).exp_val L =
      (p : ℝ) * ρ.exp_val L + (1 - (p : ℝ)) * σ.exp_val L := fun p => by
    simp only [MState.exp_val, MState.mix, HermitianMat.inner_add_left,
      HermitianMat.inner_smul_left]
  let ρA := C.boundaryStateA ρ
  let σA := C.boundaryStateA σ
  let ρIn := algStateIn ρ
  let σIn := algStateIn σ
  let C1 : ℝ := ⟪(ρA.M - σA.M) ^ 2, σA.M.cfc Inv.inv⟫
  let C2 : ℝ := ⟪(ρIn.M - σIn.M) ^ 2, σIn.M.cfc Inv.inv⟫
  have hC1_nn : 0 ≤ C1 := by
    refine HermitianMat.inner_ge_zero ?_ ?_
    · rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, pow_two]
      have hsq : (ρA.M - σA.M).mat * (ρA.M - σA.M).mat =
          (ρA.M - σA.M).mat * 1 * (ρA.M - σA.M).matᴴ := by
        rw [Matrix.mul_one, (ρA.M - σA.M).H.eq]
      rw [hsq]
      exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
    · exact HermitianMat.cfc_nonneg_of_nonneg σA.M Inv.inv
        (fun i => inv_nonneg.mpr (σA.psd.eigenvalues_nonneg i))
  have hC2_nn : 0 ≤ C2 := by
    refine HermitianMat.inner_ge_zero ?_ ?_
    · rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, pow_two]
      have hsq : (ρIn.M - σIn.M).mat * (ρIn.M - σIn.M).mat =
          (ρIn.M - σIn.M).mat * 1 * (ρIn.M - σIn.M).matᴴ := by
        rw [Matrix.mul_one, (ρIn.M - σIn.M).H.eq]
      rw [hsq]
      exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
    · exact HermitianMat.cfc_nonneg_of_nonneg σIn.M Inv.inv
        (fun i => inv_nonneg.mpr (σIn.psd.eigenvalues_nonneg i))
  have hslope_eq : -⟪ρA.M - σA.M, σA.M.log⟫ - ((ρ.exp_val L - σ.exp_val L) -
      ⟪ρIn.M - σIn.M, σIn.M.log⟫) = 0 := by
    refine eq_of_abs_le_mul_pos (add_nonneg hC1_nn hC2_nn) fun t ht0 ht1 => ?_
    let p : Prob := ⟨t, ht0.le, ht1⟩
    have hRT_mix := hA (MState.mix p ρ σ)
    have hRT_σ := hA σ
    rw [hlin_A p, hlin_In p, hlin_L p] at hRT_mix
    have hS_A := ent_mix_sub_eq ρA σA p
    have hS_In := ent_mix_sub_eq ρIn σIn p
    have hkerA_p : σA.M.ker ≤ (MState.mix p ρA σA).M.ker := by
      intro v hv
      have hvρ := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (hkerA hv)
      rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
      change ((p : ℝ) • ρA.M + (1 - (p : ℝ)) • σA.M).mat.mulVec v.ofLp = 0
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvρ, hv,
        smul_zero, smul_zero, add_zero]
    have hkerIn_p : σIn.M.ker ≤ (MState.mix p ρIn σIn).M.ker := by
      intro v hv
      have hvρ := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (hkerIn hv)
      rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
      change ((p : ℝ) • ρIn.M + (1 - (p : ℝ)) • σIn.M).mat.mulVec v.ofLp = 0
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvρ, hv,
        smul_zero, smul_zero, add_zero]
    have hA_nn := relative_inner_nonneg (MState.mix p ρA σA) σA hkerA_p
    have hIn_nn := relative_inner_nonneg (MState.mix p ρIn σIn) σIn hkerIn_p
    have hA_le := relative_inner_mix_le_sq ρA σA hkerA p
    have hIn_le := relative_inner_mix_le_sq ρIn σIn hkerIn p
    have hcomb : t * (-⟪ρA.M - σA.M, σA.M.log⟫ -
        ((ρ.exp_val L - σ.exp_val L) - ⟪ρIn.M - σIn.M, σIn.M.log⟫)) =
        ⟪(MState.mix p ρA σA).M, (MState.mix p ρA σA).M.log - σA.M.log⟫ -
        ⟪(MState.mix p ρIn σIn).M, (MState.mix p ρIn σIn).M.log - σIn.M.log⟫ := by
      change (p : ℝ) * _ = _
      linarith
    have habs_t : |t * (-⟪ρA.M - σA.M, σA.M.log⟫ -
        ((ρ.exp_val L - σ.exp_val L) - ⟪ρIn.M - σIn.M, σIn.M.log⟫))| ≤
        t ^ 2 * (C1 + C2) := by
      rw [hcomb, abs_le]
      change -(t ^ 2 * (C1 + C2)) ≤ _ ∧ _ ≤ t ^ 2 * (C1 + C2)
      change ⟪(MState.mix p ρA σA).M, (MState.mix p ρA σA).M.log - σA.M.log⟫ ≤
        t ^ 2 * C1 at hA_le
      change ⟪(MState.mix p ρIn σIn).M, (MState.mix p ρIn σIn).M.log - σIn.M.log⟫ ≤
        t ^ 2 * C2 at hIn_le
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos ht0] at habs_t
    nlinarith
  have hRT_ρ := hA ρ
  have hRT_σ := hA σ
  rw [Sᵥₙ_eq_neg_trace_log, Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm ρA.M.log ρA.M,
    HermitianMat.inner_comm ρIn.M.log ρIn.M] at hRT_ρ
  rw [Sᵥₙ_eq_neg_trace_log, Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm σA.M.log σA.M,
    HermitianMat.inner_comm σIn.M.log σIn.M] at hRT_σ
  rw [HermitianMat.inner_sub_left, HermitianMat.inner_sub_left]
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_sub_right] at hslope_eq
  linarith

private theorem fullRank_relativeEntAbar_implies_reconstructsIn
    [Nonempty Sector] [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (hrel : ∀ ρ σ : MState (CodeIdx BulkIn BulkOut), σ.M.mat.PosDef →
      qRelativeEnt (C.boundaryStateAbar ρ) (C.boundaryStateAbar σ) =
        qRelativeEnt (algStateOut ρ) (algStateOut σ)) :
    C.ReconstructsIn := by
  rw [reconstructsIn_iff_compressesOutToCommutant]
  intro X
  have : Nonempty (CodeIdx BulkIn BulkOut) :=
    ⟨⟨Classical.arbitrary Sector, (Classical.arbitrary _, Classical.arbitrary _)⟩⟩
  have hU_inv : ∀ (U : 𝐔[CodeIdx BulkIn BulkOut]), IsInBulkAlgebra U.val →
      ∀ ρ : MState (CodeIdx BulkIn BulkOut),
        C.boundaryStateAbar (ρ.U_conj U) = C.boundaryStateAbar ρ := by
    intro U hU ρ
    let half : Prob := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    let σ : MState (CodeIdx BulkIn BulkOut) := MState.mix half ρ MState.uniform
    have hσ_pd : σ.M.mat.PosDef := by
      have hunif_pd : (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m.PosDef := by
        rw [MState.uniform, MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
          Matrix.posDef_diagonal_iff]
        intro x
        simp only [ProbDistribution.uniform_def]
        exact Complex.zero_lt_real.mpr (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨σ.Hermitian, fun x hx => ?_⟩
      change 0 < star x ⬝ᵥ (((half : ℝ) : ℂ) • ρ.m + ((1 - (half : ℝ) : ℝ) : ℂ) •
        (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m).mulVec x
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : 0 ≤ ((half : ℝ) : ℂ) * (star x ⬝ᵥ ρ.m.mulVec x) :=
        mul_nonneg (Complex.zero_le_real.mpr half.property.1) (posSemidef_dot_nonneg ρ.psd x)
      have h2 : 0 < ((1 - (half : ℝ) : ℝ) : ℂ) *
          (star x ⬝ᵥ (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m.mulVec x) :=
        mul_pos (Complex.zero_lt_real.mpr (by norm_num [half])) (posDef_dot_pos hunif_pd hx)
      exact add_pos_of_nonneg_of_pos h1 h2
    have halg_inv : algStateOut (σ.U_conj U) = algStateOut σ := by
      rcases hU with ⟨f, hf⟩
      have hfU : ∀ α, (f α)ᴴ * f α = 1 := fun α => by
        have hu := unitary_ct_mul U
        rw [hf, embedIn_conjTranspose, embedIn_mul] at hu
        ext i₁ i₂
        have he := congrFun₂ hu ⟨α, (i₁, Classical.arbitrary (BulkOut α))⟩
          ⟨α, (i₂, Classical.arbitrary (BulkOut α))⟩
        simp only [embedIn, ↓reduceDIte, ↓reduceIte, Matrix.one_apply, Sigma.mk.inj_iff,
          Prod.mk.injEq, heq_eq_eq, true_and, and_true] at he
        exact he
      apply MState.ext_m
      ext ⟨α, j₁⟩ ⟨β, j₂⟩
      change algMatOut (σ.U_conj U) ⟨α, j₁⟩ ⟨β, j₂⟩ = algMatOut σ ⟨α, j₁⟩ ⟨β, j₂⟩
      by_cases hαβ : α = β
      · subst hαβ
        simp only [algMatOut, ↓reduceDIte]
        change (∑ i : BulkIn α, (U.val * σ.m * U.valᴴ) ⟨α, (i, j₁)⟩ ⟨α, (i, j₂)⟩) = _
        rw [hf, embedIn_conjTranspose]
        have hstep : ∀ i : BulkIn α,
            (embedIn (BulkOut := BulkOut) f * σ.m * embedIn (BulkOut := BulkOut) (fun γ => (f γ)ᴴ))
              ⟨α, (i, j₁)⟩ ⟨α, (i, j₂)⟩ =
            ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
              f α i i₁ * σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₂)⟩ * star (f α i i₂) := fun i => by
          simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single α]
          · have hinner : ∑ i₂ : BulkIn α, ∑ l : BulkOut α,
                (∑ γ : Sector, ∑ i₁ : BulkIn γ, ∑ l₁ : BulkOut γ,
                  embedIn (BulkOut := BulkOut) f ⟨α, (i, j₁)⟩ ⟨γ, (i₁, l₁)⟩ *
                    σ.m ⟨γ, (i₁, l₁)⟩ ⟨α, (i₂, l)⟩) *
                embedIn (BulkOut := BulkOut) (fun γ => (f γ)ᴴ) ⟨α, (i₂, l)⟩ ⟨α, (i, j₂)⟩ =
                ∑ i₂ : BulkIn α, ∑ i₁ : BulkIn α,
                  f α i i₁ * σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₂)⟩ * star (f α i i₂) := by
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_eq_single j₂]
              · simp only [embedIn_same, ↓reduceIte, Matrix.conjTranspose_apply]
                rw [Finset.sum_eq_single α]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  rw [Finset.sum_eq_single j₁]
                  · simp [embedIn_same]
                  · intro l₁ _ hl₁; simp [embedIn_same, Ne.symm hl₁]
                  · intro hm; exact absurd (Finset.mem_univ j₁) hm
                · intro γ _ hγα
                  refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun l₁ _ => by
                    simp [embedIn_ne (Ne.symm hγα)]
                · intro hm; exact absurd (Finset.mem_univ α) hm
              · intro l _ hl; simp [embedIn_same, hl]
              · intro hm; exact absurd (Finset.mem_univ j₂) hm
            rw [hinner, Finset.sum_comm]
          · intro γ _ hγα
            refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun l _ => by
              simp [embedIn_ne hγα]
          · intro hm; exact absurd (Finset.mem_univ α) hm
        simp_rw [hstep]
        calc
          ∑ i : BulkIn α, ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
              f α i i₁ * σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₂)⟩ * star (f α i i₂)
            = ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
                (∑ i : BulkIn α, star (f α i i₂) * f α i i₁) *
                  σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₂)⟩ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i₁ : BulkIn α, ∑ i₂ : BulkIn α,
                (if i₂ = i₁ then 1 else 0) * σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₂, j₂)⟩ := by
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
              have h := congrFun₂ (hfU α) i₂ i₁
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
              rw [h]
          _ = ∑ i₁ : BulkIn α, σ.m ⟨α, (i₁, j₁)⟩ ⟨α, (i₁, j₂)⟩ := by
              refine Finset.sum_congr rfl fun i₁ _ => by simp
      · simp [algMatOut, hαβ]
    have hrel0 : qRelativeEnt (C.boundaryStateAbar (σ.U_conj U)) (C.boundaryStateAbar σ) = 0 := by
      rw [hrel (σ.U_conj U) σ hσ_pd, halg_inv, qRelativeEnt_zero_iff]
    have hσ_eq : C.boundaryStateAbar (σ.U_conj U) = C.boundaryStateAbar σ :=
      (qRelativeEnt_zero_iff _ _).mp hrel0
    have hunif_conj :
        (MState.uniform : MState (CodeIdx BulkIn BulkOut)).U_conj U = MState.uniform := by
      apply MState.ext_m
      change U.val * (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m * U.valᴴ = _
      have hm : (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m =
          (((Fintype.card (CodeIdx BulkIn BulkOut) : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp [MState.uniform, MState.m, MState.coe_ofClassical]
        · simp [MState.uniform, MState.m, MState.coe_ofClassical, hxy]
      rw [hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_ct U]
    have hmix_conj : σ.U_conj U = MState.mix half (ρ.U_conj U) MState.uniform := by
      apply MState.ext_m
      change U.val * (((half : ℝ) : ℂ) • ρ.m + ((1 - (half : ℝ) : ℝ) : ℂ) •
          (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m) * U.valᴴ =
        ((half : ℝ) : ℂ) • (U.val * ρ.m * U.valᴴ) +
        ((1 - (half : ℝ) : ℝ) : ℂ) • (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      have hu := congrArg MState.m hunif_conj
      change U.val * (MState.uniform : MState (CodeIdx BulkIn BulkOut)).m * U.valᴴ = _ at hu
      rw [hu]
    rw [hmix_conj] at hσ_eq
    apply MState.ext_m
    ext b₁ b₂
    have he := congrFun₂ (congrArg MState.m hσ_eq) b₁ b₂
    have hlin : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        (C.boundaryStateAbar (MState.mix half τ MState.uniform)).m b₁ b₂ =
        ((half : ℝ) : ℂ) * (C.boundaryStateAbar τ).m b₁ b₂ +
        ((1 - (half : ℝ) : ℝ) : ℂ) * (C.boundaryStateAbar MState.uniform).m b₁ b₂ := fun τ => by
      simp only [SubalgebraCode.boundaryStateAbar, SubalgebraCode.encode, MState.m,
        MState.traceLeft_M, HermitianMat.traceLeft_mat, MState.conj_isometry,
        HermitianMat.conj_apply_mat, MState.mix, HermitianMat.mat_add, HermitianMat.mat_smul,
        Matrix.traceLeft_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hlin (ρ.U_conj U), hlin ρ] at he
    have hhalf_ne : ((half : ℝ) : ℂ) ≠ 0 := by norm_num [half]
    exact mul_left_cancel₀ hhalf_ne (add_right_cancel he)
  have hcomm_herm : ∀ (H : HermitianMat Abar ℂ) (U : 𝐔[CodeIdx BulkIn BulkOut]),
      IsInBulkAlgebra U.val →
      U.val * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) =
        (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) * U.val := by
    intro H U hU
    let Y : HermitianMat (CodeIdx BulkIn BulkOut) ℂ :=
      ((1 : HermitianMat A ℂ) ⊗ₖ H).conj C.Vᴴ
    have hYmat : Y.mat = C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V := by
      simp [Y, HermitianMat.conj_apply_mat, HermitianMat.kronecker_mat, HermitianMat.mat_one,
        Matrix.conjTranspose_conjTranspose]
    have hexp_eq : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
        ρ.exp_val (Y.conj U.valᴴ - Y) = 0 := fun ρ => by
      have h1 : ∀ τ : MState (CodeIdx BulkIn BulkOut),
          τ.exp_val Y = (C.boundaryStateAbar τ).exp_val H := fun τ => by
        rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
          HermitianMat.inner_eq_re_trace, hYmat]
        congr 1
        calc
          (τ.m * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V)).trace
            = ((τ.m * C.Vᴴ) * (((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = ((((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) * (τ.m * C.Vᴴ)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (((1 : Matrix A A ℂ) ⊗ₖ H.mat) * (C.V * τ.m * C.Vᴴ)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = (C.V * τ.m * C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat)).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((C.V * τ.m * C.Vᴴ).traceLeft * H.mat).trace :=
              Matrix.trace_mul_one_kron_right _ _
      have h2 : ρ.exp_val (Y.conj U.valᴴ) = (ρ.U_conj U).exp_val Y := by
        rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
          HermitianMat.inner_eq_re_trace]
        congr 1
        change (ρ.m * (U.valᴴ * Y.mat * U.valᴴᴴ)).trace = (U.val * ρ.m * U.valᴴ * Y.mat).trace
        rw [Matrix.conjTranspose_conjTranspose]
        calc
          (ρ.m * (U.valᴴ * Y.mat * U.val)).trace
            = ((ρ.m * U.valᴴ) * (Y.mat * U.val)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = ((Y.mat * U.val) * (ρ.m * U.valᴴ)).trace := Matrix.trace_mul_comm _ _
          _ = (Y.mat * (U.val * ρ.m * U.valᴴ)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = (U.val * ρ.m * U.valᴴ * Y.mat).trace := Matrix.trace_mul_comm _ _
      rw [MState.exp_val, HermitianMat.inner_sub_left]
      change ρ.exp_val (Y.conj U.valᴴ) - ρ.exp_val Y = 0
      rw [h2, h1 (ρ.U_conj U), h1 ρ, hU_inv U hU ρ, sub_self]
    have hdiff0 := hermitian_eq_zero_of_exp_val_zero (Y.conj U.valᴴ - Y) hexp_eq
    have hconj : Y.conj U.valᴴ = Y := sub_eq_zero.mp hdiff0
    have hmat := congrArg HermitianMat.mat hconj
    change U.valᴴ * Y.mat * U.valᴴᴴ = Y.mat at hmat
    rw [Matrix.conjTranspose_conjTranspose, hYmat] at hmat
    calc
      U.val * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V)
        = U.val * (U.valᴴ * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) * U.val) := by rw [hmat]
      _ = (U.val * U.valᴴ) * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) * U.val := by
          simp only [Matrix.mul_assoc]
      _ = (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H.mat) * C.V) * U.val := by
          rw [unitary_mul_ct U, Matrix.one_mul]
  rw [isInCommutant_iff_commutes]
  refine of_unitaries_in_bulkAlgebra
    (P := fun O => O * (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V) =
      (C.Vᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) * C.V) * O)
    (fun A₁ A₂ h1 h2 => by rw [Matrix.add_mul, Matrix.mul_add, h1, h2])
    (fun z A₁ h1 => by rw [Matrix.smul_mul, Matrix.mul_smul, h1])
    (fun U hU => ?_)
  let H₁ : HermitianMat Abar ℂ := ⟨(2⁻¹ : ℂ) • (X + Xᴴ), by
    change ((2⁻¹ : ℂ) • (X + Xᴴ))ᴴ = _
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]⟩
  let H₂ : HermitianMat Abar ℂ := ⟨(-(2⁻¹ : ℂ) * Complex.I) • (X - Xᴴ), by
    change ((-(2⁻¹ : ℂ) * Complex.I) • (X - Xᴴ))ᴴ = _
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_neg, star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I,
      map_sub, Complex.conj_conj]
    ring⟩
  have hX : X = H₁.mat + Complex.I • H₂.mat := by
    ext a b
    simp only [H₁, H₂, HermitianMat.mat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hX, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, hcomm_herm H₁ U hU, hcomm_herm H₂ U hU]

theorem areaOperator_forced_central_and_nonneg
    [Nonempty Sector] [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut)
    (L : HermitianMat (CodeIdx BulkIn BulkOut) ℂ)
    (hA : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateA ρ) = ρ.exp_val L + Sᵥₙ (algStateIn ρ))
    (hAbar : ∀ ρ : MState (CodeIdx BulkIn BulkOut),
      Sᵥₙ (C.boundaryStateAbar ρ) = ρ.exp_val L + Sᵥₙ (algStateOut ρ)) :
    C.HasComplementaryRecovery ∧ IsInCenter L.mat ∧ 0 ≤ L ∧ L = C.areaOperator := by
  let Lswap : HermitianMat (CodeIdx BulkOut BulkIn) ℂ :=
    ⟨L.mat.submatrix swapIdxEquiv swapIdxEquiv, by
      ext x y
      have h := congrFun₂ L.H.eq (swapIdxEquiv x) (swapIdxEquiv y)
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h⟩
  have hswap_exp : ∀ τ : MState (CodeIdx BulkOut BulkIn),
      τ.exp_val Lswap = (τ.relabel swapIdxEquiv.symm).exp_val L := fun τ => by
    rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
      HermitianMat.inner_eq_re_trace]
    congr 1
    change (∑ c₁ : CodeIdx BulkOut BulkIn, ∑ c₂ : CodeIdx BulkOut BulkIn,
        τ.m c₁ c₂ * L.mat (swapIdxEquiv c₂) (swapIdxEquiv c₁)) =
      ∑ c₁ : CodeIdx BulkIn BulkOut, ∑ c₂ : CodeIdx BulkIn BulkOut,
        τ.m (swapIdxEquiv.symm c₁) (swapIdxEquiv.symm c₂) * L.mat c₂ c₁
    rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).sum_comp]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).sum_comp]
    refine Finset.sum_congr rfl fun c₂ _ => by
      rw [(swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm_apply_apply,
        (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm_apply_apply]
  have hAbar_swap : ∀ τ : MState (CodeIdx BulkOut BulkIn),
      Sᵥₙ ((swapCode C).boundaryStateA τ) = τ.exp_val Lswap + Sᵥₙ (algStateIn τ) := by
    intro τ
    let ρ : MState (CodeIdx BulkIn BulkOut) := τ.relabel swapIdxEquiv.symm
    have hτ : τ = swapState ρ := by
      apply MState.ext_m
      ext x y
      simp [ρ, swapState, swapIdxEquiv]
    rw [hτ, swapCode_boundaryStateA, swapCode_algStateIn, hswap_exp]
    have hρ : (swapState ρ).relabel swapIdxEquiv.symm = ρ := by
      apply MState.ext_m
      ext x y
      simp [swapState, swapIdxEquiv]
    rw [hρ]
    exact hAbar ρ
  have hrelA : ∀ ρ σ : MState (CodeIdx BulkIn BulkOut), σ.M.mat.PosDef →
      qRelativeEnt (C.boundaryStateA ρ) (C.boundaryStateA σ) =
        qRelativeEnt (algStateIn ρ) (algStateIn σ) :=
    rt_A_implies_fullRank_relativeEnt_A C L hA
  have hrelAbar : ∀ ρ σ : MState (CodeIdx BulkIn BulkOut), σ.M.mat.PosDef →
      qRelativeEnt (C.boundaryStateAbar ρ) (C.boundaryStateAbar σ) =
        qRelativeEnt (algStateOut ρ) (algStateOut σ) := by
    intro ρ σ hσ
    rw [← swapCode_boundaryStateA C ρ, ← swapCode_boundaryStateA C σ,
      ← swapCode_algStateIn ρ, ← swapCode_algStateIn σ]
    have hσ' : (swapState σ).M.mat.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(swapState σ).Hermitian, fun x hx => ?_⟩
      let y : CodeIdx BulkIn BulkOut → ℂ := fun c => x (swapIdxEquiv.symm c)
      have hy0 : y ≠ 0 := by
        intro h0
        apply hx
        funext c
        have := congrFun h0 (swapIdxEquiv c)
        simpa [y] using this
      have hpos := posDef_dot_pos hσ hy0
      have heq : star x ⬝ᵥ (swapState σ).m.mulVec x = star y ⬝ᵥ σ.m.mulVec y := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, swapState, MState.relabel_m,
          Matrix.submatrix_apply, y]
        rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).sum_comp]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [(swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm_apply_apply]
        congr 1
        rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).sum_comp]
        refine Finset.sum_congr rfl fun c₂ _ => by
          rw [(swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm_apply_apply]
      rw [heq]
      exact hpos
    exact rt_A_implies_fullRank_relativeEnt_A (swapCode C) Lswap hAbar_swap
      (swapState ρ) (swapState σ) hσ'
  have hrecIn : C.ReconstructsIn :=
    fullRank_relativeEntAbar_implies_reconstructsIn C hrelAbar
  have hrecOut : C.ReconstructsOut := by
    rw [← swapCode_reconstructsIn_iff C]
    refine fullRank_relativeEntAbar_implies_reconstructsIn (swapCode C) fun ρ' σ' hσ' => ?_
    let ρ : MState (CodeIdx BulkIn BulkOut) := ρ'.relabel swapIdxEquiv.symm
    let σ : MState (CodeIdx BulkIn BulkOut) := σ'.relabel swapIdxEquiv.symm
    have hρ' : ρ' = swapState ρ := by
      apply MState.ext_m; ext x y; simp [ρ, swapState, swapIdxEquiv]
    have hσeq : σ' = swapState σ := by
      apply MState.ext_m; ext x y; simp [σ, swapState, swapIdxEquiv]
    have hσ_pd : σ.M.mat.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨σ.Hermitian, fun x hx => ?_⟩
      let y : CodeIdx BulkOut BulkIn → ℂ := fun c => x (swapIdxEquiv c)
      have hy0 : y ≠ 0 := by
        intro h0
        apply hx
        funext c
        have := congrFun h0 (swapIdxEquiv.symm c)
        simpa [y] using this
      have hpos := posDef_dot_pos hσ' hy0
      have heq : star x ⬝ᵥ σ.m.mulVec x = star y ⬝ᵥ σ'.m.mulVec y := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σ, MState.relabel_m,
          Matrix.submatrix_apply, y]
        rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm.sum_comp]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [(swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).apply_symm_apply]
        congr 1
        rw [← (swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).symm.sum_comp]
        refine Finset.sum_congr rfl fun c₂ _ => by
          rw [(swapIdxEquiv (BulkIn := BulkIn) (BulkOut := BulkOut)).apply_symm_apply]
      rw [heq]
      exact hpos
    have hswapAbar : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        (swapCode C).boundaryStateAbar (swapState τ) = C.boundaryStateA τ := fun τ => by
      have h1 := swapCode_boundaryStateA (swapCode C) (swapState τ)
      have hinv : swapCode (swapCode C) = C := by cases C; rfl
      have hst : swapState (swapState τ) = τ := by
        apply MState.ext_m; ext x y; simp [swapState, swapIdxEquiv]
      rw [hinv, hst] at h1
      exact h1.symm
    have hswapAlgOut : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        algStateOut (swapState τ) = algStateIn τ := fun τ => by
      have h1 := swapCode_algStateIn (swapState τ)
      have hst : swapState (swapState τ) = τ := by
        apply MState.ext_m; ext x y; simp [swapState, swapIdxEquiv]
      rw [hst] at h1
      exact h1.symm
    rw [hρ', hσeq, hswapAbar, hswapAbar, hswapAlgOut, hswapAlgOut]
    exact hrelA ρ σ hσ_pd
  have hrec : C.HasComplementaryRecovery := ⟨hrecIn, hrecOut⟩
  have hmain := complementaryRecovery_areaOperator_entropy_and_relative_entropy C hrec
  have hLeq : L = C.areaOperator := hmain.2.2.2.2.2.2 L hA
  refine ⟨hrec, ?_, ?_, hLeq⟩
  · rw [hLeq]; exact hmain.1
  · rw [hLeq]; exact hmain.2.1

theorem harlow_theorem_1_1_equivalence
    [Nonempty Sector] [∀ α, Nonempty (BulkIn α)] [∀ α, Nonempty (BulkOut α)]
    (C : SubalgebraCode A Abar Sector BulkIn BulkOut) :
    (C.HasComplementaryRecovery ↔ C.HasAreaOperatorEntropySplit) ∧
    (C.HasAreaOperatorEntropySplit ↔ C.HasRelativeEntropyEquality) ∧
    (C.HasComplementaryRecovery ↔ C.HasRelativeEntropyEquality) := by
  have h12 : C.HasComplementaryRecovery → C.HasAreaOperatorEntropySplit := fun hrec => by
    have h := complementaryRecovery_areaOperator_entropy_and_relative_entropy C hrec
    exact ⟨C.areaOperator, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h21 : C.HasAreaOperatorEntropySplit → C.HasComplementaryRecovery := by
    rintro ⟨L, _, _, hA, hAbar⟩
    exact (areaOperator_forced_central_and_nonneg C L hA hAbar).1
  have h13 : C.HasComplementaryRecovery → C.HasRelativeEntropyEquality := fun hrec =>
    (complementaryRecovery_areaOperator_entropy_and_relative_entropy C hrec).2.2.2.2.2.1
  have h31 : C.HasRelativeEntropyEquality → C.HasComplementaryRecovery := by
    rintro ⟨hrelA, hrelAbar⟩
    refine ⟨fullRank_relativeEntAbar_implies_reconstructsIn C (fun ρ σ _ => hrelAbar ρ σ), ?_⟩
    rw [← swapCode_reconstructsIn_iff C]
    refine fullRank_relativeEntAbar_implies_reconstructsIn (swapCode C) fun ρ' σ' _ => ?_
    let ρ : MState (CodeIdx BulkIn BulkOut) := ρ'.relabel swapIdxEquiv.symm
    let σ : MState (CodeIdx BulkIn BulkOut) := σ'.relabel swapIdxEquiv.symm
    have hρ' : ρ' = swapState ρ := by
      apply MState.ext_m; ext x y; simp [ρ, swapState, swapIdxEquiv]
    have hσ' : σ' = swapState σ := by
      apply MState.ext_m; ext x y; simp [σ, swapState, swapIdxEquiv]
    have hswapAbar : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        (swapCode C).boundaryStateAbar (swapState τ) = C.boundaryStateA τ := fun τ => by
      have h1 := swapCode_boundaryStateA (swapCode C) (swapState τ)
      have hinv : swapCode (swapCode C) = C := by cases C; rfl
      have hst : swapState (swapState τ) = τ := by
        apply MState.ext_m; ext x y; simp [swapState, swapIdxEquiv]
      rw [hinv, hst] at h1
      exact h1.symm
    have hswapAlgOut : ∀ τ : MState (CodeIdx BulkIn BulkOut),
        algStateOut (swapState τ) = algStateIn τ := fun τ => by
      have h1 := swapCode_algStateIn (swapState τ)
      have hst : swapState (swapState τ) = τ := by
        apply MState.ext_m; ext x y; simp [swapState, swapIdxEquiv]
      rw [hst] at h1
      exact h1.symm
    rw [hρ', hσ', hswapAbar, hswapAbar, hswapAlgOut, hswapAlgOut]
    exact hrelA ρ σ
  exact ⟨⟨h12, h21⟩, ⟨fun h2 => h13 (h21 h2), fun h3 => h12 (h31 h3)⟩, ⟨h13, h31⟩⟩

end SubalgebraCodes

section ThreeQutritSpecialization

open FourQutritPerfectTensor ThreeQutritErasureCode ThreeQutritBulkEntropy
  ThreeQutritOperatorReconstruction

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

private theorem qRelativeEnt_relabel {d e : Type*} [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] (ρ σ : MState d) (f : e ≃ d) :
    qRelativeEnt (ρ.relabel f) (σ.relabel f) = qRelativeEnt ρ σ := by
  let P : Matrix e d ℂ := fun i j => if f i = j then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [P]
    rw [Finset.sum_eq_single (f.symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro i _ hi
      have hfa : f i ≠ a := fun h => hi (by rw [← h, f.symm_apply_apply])
      simp [hfa]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrel : ∀ τ : MState d, τ.relabel f = τ.conj_isometry P hP := fun τ => by
    apply MState.ext_m
    ext i j
    change τ.m (f i) (f j) = (P * τ.m * Pᴴ) i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [P]
    rw [Finset.sum_eq_single (f j)]
    · rw [Finset.sum_eq_single (f i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hrel ρ, hrel σ]
  exact qRelativeEnt_isometry ρ σ P hP

private theorem threeQutritSubalgebraCode_encode (k : Fin 3) (ρ : MState Qutrit) :
    (threeQutritSubalgebraCode k).encode (liftQutritState ρ) =
      (ThreeQutritErasureCode.encode ρ).relabel (split k) := by
  apply MState.ext_m
  ext x y
  rw [MState.relabel_m, Matrix.submatrix_apply, encode_eq_matrix]
  change ((threeQutritSubalgebraCode k).V * (liftQutritState ρ).m *
      (threeQutritSubalgebraCode k).Vᴴ) x y =
    (encoder * ρ.m * encoder.conjTranspose) (split k x) (split k y)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, threeQutritSubalgebraCode,
    liftQutritState, MState.relabel_m, threeQutritCodeEquiv, Equiv.coe_fn_mk]
  rw [← threeQutritCodeEquiv.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← threeQutritCodeEquiv.sum_comp]
  rfl

theorem threeQutritSubalgebraCode_hasComplementaryRecovery (k : Fin 3) :
    (threeQutritSubalgebraCode k).HasComplementaryRecovery := by
  constructor
  · rintro O ⟨f, rfl⟩
    have hrec_mat : ∀ (B : Matrix Qutrit Qutrit ℂ),
        (pairOperator k B ⊗ₖ (1 : Matrix Qutrit Qutrit ℂ)) * (threeQutritSubalgebraCode k).V =
          (threeQutritSubalgebraCode k).V *
            embedIn (BulkOut := fun _ : Unit => Unit) (fun _ : Unit => B) := by
      intro B
      ext x ⟨⟨⟩, ⟨a, ⟨⟩⟩⟩
      have hre := congrFun₂ (reconstruct_encoder k B) (split k x) a
      simp only [Matrix.mul_apply] at hre ⊢
      have hLHS : (∑ y : Pair × Qutrit,
            (pairOperator k B ⊗ₖ (1 : Matrix Qutrit Qutrit ℂ)) x y *
              (threeQutritSubalgebraCode k).V y ⟨(), (a, ())⟩) =
          ∑ t : Triple, reconstruct k B (split k x) t * encoder t a := by
        rw [← (split k).sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hlift : reconstruct k B (split k x) (split k y) =
            (pairOperator k B ⊗ₖ (1 : Matrix Qutrit Qutrit ℂ)) x y := by
          simp [reconstruct, liftPair, Matrix.submatrix_apply]
        rw [hlift]
        rfl
      have hRHS : (∑ c : ThreeQutritCodeIdx,
            (threeQutritSubalgebraCode k).V x c *
              embedIn (BulkOut := fun _ : Unit => Unit) (fun _ : Unit => B) c ⟨(), (a, ())⟩) =
          ∑ b : Qutrit, encoder (split k x) b * B b a := by
        rw [← threeQutritCodeEquiv.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [threeQutritSubalgebraCode, threeQutritCodeEquiv, embedIn]
      rw [hLHS, hRHS, hre]
    have hf_eq : f = fun _ : Unit => f () := funext fun u => by cases u; rfl
    have hpair_ct : (pairOperator k (f ()))ᴴ = pairOperator k (f ())ᴴ := by
      simp [pairOperator, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]
    refine ⟨pairOperator k (f ()), ?_, ?_⟩
    · rw [hf_eq]; exact hrec_mat (f ())
    · rw [hpair_ct, embedIn_conjTranspose]
      have hfct_eq : (fun u : Unit => (f u)ᴴ) = fun _ : Unit => (f ())ᴴ :=
        funext fun u => by cases u; rfl
      rw [hfct_eq]
      exact hrec_mat (f ())ᴴ
  · rintro O' ⟨g, rfl⟩
    let z : ℂ := g () () ()
    have hO'_eq : embedOut (BulkIn := fun _ : Unit => Qutrit) g =
        z • (1 : Matrix ThreeQutritCodeIdx ThreeQutritCodeIdx ℂ) := by
      funext ⟨⟨⟩, ⟨a, ⟨⟩⟩⟩ ⟨⟨⟩, ⟨b, ⟨⟩⟩⟩
      by_cases hab : a = b
      · subst hab; simp [embedOut, z]
      · have hne : (⟨(), (a, ())⟩ : ThreeQutritCodeIdx) ≠ ⟨(), (b, ())⟩ :=
          fun h => hab (by cases h; rfl)
        simp [embedOut, hab, hne]
    refine ⟨z • (1 : Matrix Qutrit Qutrit ℂ), ?_, ?_⟩
    · rw [hO'_eq, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    · rw [hO'_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

theorem threeQutritSubalgebraCode_boundaryStateA (k : Fin 3) (ρ : MState Qutrit) :
    (threeQutritSubalgebraCode k).boundaryStateA (liftQutritState ρ) =
      reduced (.pairMissing k) ρ := by
  unfold SubalgebraCode.boundaryStateA reduced
  rw [threeQutritSubalgebraCode_encode]

theorem threeQutritSubalgebraCode_boundaryStateAbar (k : Fin 3) (ρ : MState Qutrit) :
    (threeQutritSubalgebraCode k).boundaryStateAbar (liftQutritState ρ) =
      reduced (.single k) ρ := by
  unfold SubalgebraCode.boundaryStateAbar reduced
  rw [threeQutritSubalgebraCode_encode]

theorem threeQutritSubalgebraCode_areaCoeff (k : Fin 3) :
    (threeQutritSubalgebraCode k).sectorAreaCoeff () = Real.log 3 := by
  unfold SubalgebraCode.sectorAreaCoeff SubalgebraCode.sectorAncillaA
    SubalgebraCode.sectorBasisStateA
  let a₀ : Qutrit := Classical.arbitrary Qutrit
  have hpure : (MState.pure (Ket.basis (⟨(), (a₀, ())⟩ : ThreeQutritCodeIdx))) =
      liftQutritState (MState.pure (Ket.basis a₀)) := by
    apply MState.ext_m
    ext ⟨⟨⟩, ⟨a, ⟨⟩⟩⟩ ⟨⟨⟩, ⟨b, ⟨⟩⟩⟩
    simp only [MState.pure_apply, Ket.basis, Ket.apply, liftQutritState, MState.relabel_m,
      Matrix.submatrix_apply, threeQutritCodeEquiv, Equiv.coe_fn_mk]
    have h1 : (⟨(), (a₀, ())⟩ : ThreeQutritCodeIdx) = ⟨(), (a, ())⟩ ↔ a₀ = a := by
      constructor
      · intro h; cases h; rfl
      · intro h; rw [h]
    have h2 : (⟨(), (a₀, ())⟩ : ThreeQutritCodeIdx) = ⟨(), (b, ())⟩ ↔ a₀ = b := by
      constructor
      · intro h; cases h; rfl
      · intro h; rw [h]
    simp [h1, h2]
  change Sᵥₙ ((threeQutritSubalgebraCode k).boundaryStateA
      (MState.pure (Ket.basis (⟨(), (a₀, ())⟩ : ThreeQutritCodeIdx)))) = Real.log 3
  rw [hpure, threeQutritSubalgebraCode_boundaryStateA]
  change Sᵥₙ ((ThreeQutritErasureCode.encode (MState.pure (Ket.basis a₀))).relabel
      (split k)).traceRight = Real.log 3
  rw [entropy_pair, Sᵥₙ_of_pure_zero, zero_add]

theorem threeQutrit_entropy_and_relative_entropy_from_general
    (k : Fin 3) (ρ σ : MState Qutrit) :
    Sᵥₙ (reduced (.pairMissing k) ρ) = Real.log 3 + Sᵥₙ ρ ∧
    Sᵥₙ (reduced (.single k) ρ) = Real.log 3 ∧
    qRelativeEnt (reduced (.pairMissing k) ρ) (reduced (.pairMissing k) σ) =
      qRelativeEnt ρ σ := by
  have hmain := complementaryRecovery_areaOperator_entropy_and_relative_entropy
    (threeQutritSubalgebraCode k) (threeQutritSubalgebraCode_hasComplementaryRecovery k)
  let eIn : BulkInIdx (fun _ : Unit => Qutrit) ≃ Qutrit :=
    { toFun := fun x => x.2
      invFun := fun a => ⟨(), a⟩
      left_inv := fun ⟨⟨⟩, _⟩ => rfl
      right_inv := fun _ => rfl }
  let eOut : BulkOutIdx (fun _ : Unit => Unit) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨(), ()⟩
      left_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl
      right_inv := fun ⟨⟩ => rfl }
  have halgIn : ∀ τ : MState Qutrit, algStateIn (liftQutritState τ) = τ.relabel eIn := fun τ => by
    apply MState.ext_m
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    change algMatIn (liftQutritState τ) ⟨(), a⟩ ⟨(), b⟩ = τ.m a b
    simp [algMatIn, liftQutritState, MState.relabel_m, threeQutritCodeEquiv]
  have hexp : (liftQutritState ρ).exp_val (threeQutritSubalgebraCode k).areaOperator =
      Real.log 3 := by
    rw [SubalgebraCode.areaOperator, exp_val_centerHerm, Finset.univ_unique,
      Finset.sum_singleton, threeQutritSubalgebraCode_areaCoeff]
    have hp1 : ((sectorProb (liftQutritState ρ)) () : ℝ) = 1 := by
      have hnorm := (sectorProb (liftQutritState ρ)).normalized
      rwa [Finset.univ_unique, Finset.sum_singleton] at hnorm
    rw [hp1, one_mul]
  have hS_in : Sᵥₙ (algStateIn (liftQutritState ρ)) = Sᵥₙ ρ := by
    rw [halgIn, Sᵥₙ_relabel]
  have hS_out : Sᵥₙ (algStateOut (liftQutritState ρ)) = 0 := by
    have hre : Sᵥₙ (algStateOut (liftQutritState ρ)) =
        Sᵥₙ ((algStateOut (liftQutritState ρ)).relabel eOut.symm) :=
      (Sᵥₙ_relabel _ eOut.symm).symm
    rw [hre]
    exact Sᵥₙ_unit_zero _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hmain.2.2.1 (liftQutritState ρ)
    rw [threeQutritSubalgebraCode_boundaryStateA, hexp, hS_in] at h1
    exact h1
  · have h2 := hmain.2.2.2.1 (liftQutritState ρ)
    rw [threeQutritSubalgebraCode_boundaryStateAbar, hexp, hS_out, add_zero] at h2
    exact h2
  · have h3 := hmain.2.2.2.2.2.1.1 (liftQutritState ρ) (liftQutritState σ)
    rw [threeQutritSubalgebraCode_boundaryStateA, threeQutritSubalgebraCode_boundaryStateA,
      halgIn ρ, halgIn σ, qRelativeEnt_relabel] at h3
    exact h3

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
  constructor
  · rintro O ⟨f, rfl⟩
    let mkA : (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ) →
        Matrix TwoSectorBoundary TwoSectorBoundary ℂ := fun h p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then h p.1 p.2.1 q.2.1 else 0
    have hmulA : ∀ h : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ,
        (mkA h ⊗ₖ (1 : Matrix TwoSectorBoundary TwoSectorBoundary ℂ)) *
          twoSectorNonScalarCode.V =
          twoSectorNonScalarCode.V * embedIn (BulkOut := fun _ : Fin 2 => Fin 2) h := by
      intro h
      ext ⟨⟨α, ⟨i, r⟩⟩, ⟨β, ⟨j, s⟩⟩⟩ ⟨γ, ⟨i', j'⟩⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hLHS : ∑ y : TwoSectorBoundary × TwoSectorBoundary,
            (mkA h ⊗ₖ (1 : Matrix TwoSectorBoundary TwoSectorBoundary ℂ))
              ((α, (i, r)), (β, (j, s))) y * twoSectorNonScalarCode.V y ⟨γ, (i', j')⟩ =
          h α i i' * twoSectorEncoder ((α, (i', r)), (β, (j, s))) ⟨γ, (i', j')⟩ := by
        rw [Finset.sum_eq_single ((α, (i', r)), (β, (j, s)))]
        · rw [Matrix.kronecker_apply, Matrix.one_apply]
          simp only [mkA, twoSectorNonScalarCode, ↓reduceIte, and_self, mul_one]
        · rintro ⟨⟨α', ⟨k, r'⟩⟩, ⟨β', ⟨j'', s'⟩⟩⟩ _ hne
          rw [Matrix.kronecker_apply, Matrix.one_apply]
          simp only [mkA, twoSectorNonScalarCode]
          by_cases h1 : α = α' ∧ r = r'
          · rcases h1 with ⟨rfl, rfl⟩
            by_cases h2 : (β, (j, s)) = (β', (j'', s'))
            · rcases Prod.mk.inj h2 with ⟨rfl, hjs⟩
              rcases Prod.mk.inj hjs with ⟨rfl, rfl⟩
              have hk : k ≠ i' := fun hk => hne (by rw [hk])
              simp [twoSectorEncoder, hk]
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hRHS : ∑ c : TwoSectorCodeIdx,
            twoSectorNonScalarCode.V ((α, (i, r)), (β, (j, s))) c *
              embedIn (BulkOut := fun _ : Fin 2 => Fin 2) h c ⟨γ, (i', j')⟩ =
          twoSectorEncoder ((α, (i, r)), (β, (j, s))) ⟨γ, (i, j')⟩ * h γ i i' := by
        rw [Finset.sum_eq_single (⟨γ, (i, j')⟩ : TwoSectorCodeIdx)]
        · simp [twoSectorNonScalarCode, embedIn]
        · rintro ⟨δ, ⟨k, l⟩⟩ _ hne
          simp only [twoSectorNonScalarCode, embedIn]
          by_cases hδ : δ = γ
          · subst hδ
            by_cases hl : l = j'
            · subst hl
              have hk : i ≠ k := fun hk => hne (by rw [hk])
              simp [twoSectorEncoder, hk]
            · simp [hl]
          · simp [hδ]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hLHS, hRHS]
      by_cases hcond : α = γ ∧ β = γ ∧ j = j'
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp [twoSectorEncoder, mul_comm]
      · have h1 : twoSectorEncoder ((α, (i', r)), (β, (j, s))) ⟨γ, (i', j')⟩ = 0 := by
          simp [twoSectorEncoder, hcond]
        have h2 : twoSectorEncoder ((α, (i, r)), (β, (j, s))) ⟨γ, (i, j')⟩ = 0 := by
          simp [twoSectorEncoder, hcond]
        rw [h1, h2, mul_zero, zero_mul]
    have hctA : (mkA f)ᴴ = mkA (fun α => (f α)ᴴ) := by
      ext ⟨α, ⟨i, r⟩⟩ ⟨β, ⟨i', r'⟩⟩
      rw [Matrix.conjTranspose_apply]
      by_cases h1 : α = β ∧ r = r'
      · rcases h1 with ⟨rfl, rfl⟩; simp [mkA]
      · have h2 : ¬ (β = α ∧ r' = r) := fun hc => h1 ⟨hc.1.symm, hc.2.symm⟩
        simp [mkA, h1, h2]
    refine ⟨mkA f, hmulA f, ?_⟩
    rw [hctA, embedIn_conjTranspose]
    exact hmulA (fun α => (f α)ᴴ)
  · rintro O' ⟨g, rfl⟩
    let mkB : (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ) →
        Matrix TwoSectorBoundary TwoSectorBoundary ℂ := fun h p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then h p.1 p.2.1 q.2.1 else 0
    have hmulB : ∀ h : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ,
        ((1 : Matrix TwoSectorBoundary TwoSectorBoundary ℂ) ⊗ₖ mkB h) *
          twoSectorNonScalarCode.V =
          twoSectorNonScalarCode.V * embedOut (BulkIn := fun _ : Fin 2 => Fin 2) h := by
      intro h
      ext ⟨⟨α, ⟨i, r⟩⟩, ⟨β, ⟨j, s⟩⟩⟩ ⟨γ, ⟨i', j'⟩⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hLHS : ∑ y : TwoSectorBoundary × TwoSectorBoundary,
            ((1 : Matrix TwoSectorBoundary TwoSectorBoundary ℂ) ⊗ₖ mkB h)
              ((α, (i, r)), (β, (j, s))) y * twoSectorNonScalarCode.V y ⟨γ, (i', j')⟩ =
          h β j j' * twoSectorEncoder ((α, (i, r)), (β, (j', s))) ⟨γ, (i', j')⟩ := by
        rw [Finset.sum_eq_single ((α, (i, r)), (β, (j', s)))]
        · rw [Matrix.kronecker_apply, Matrix.one_apply]
          simp only [mkB, twoSectorNonScalarCode, ↓reduceIte, and_self, one_mul]
        · rintro ⟨⟨α', ⟨k, r'⟩⟩, ⟨β', ⟨l, s'⟩⟩⟩ _ hne
          rw [Matrix.kronecker_apply, Matrix.one_apply]
          simp only [mkB, twoSectorNonScalarCode]
          by_cases h1 : (α, (i, r)) = (α', (k, r'))
          · rcases Prod.mk.inj h1 with ⟨rfl, hir⟩
            rcases Prod.mk.inj hir with ⟨rfl, rfl⟩
            by_cases h2 : β = β' ∧ s = s'
            · rcases h2 with ⟨rfl, rfl⟩
              have hl : l ≠ j' := fun hl => hne (by rw [hl])
              simp [twoSectorEncoder, hl]
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hRHS : ∑ c : TwoSectorCodeIdx,
            twoSectorNonScalarCode.V ((α, (i, r)), (β, (j, s))) c *
              embedOut (BulkIn := fun _ : Fin 2 => Fin 2) h c ⟨γ, (i', j')⟩ =
          twoSectorEncoder ((α, (i, r)), (β, (j, s))) ⟨γ, (i', j)⟩ * h γ j j' := by
        rw [Finset.sum_eq_single (⟨γ, (i', j)⟩ : TwoSectorCodeIdx)]
        · simp [twoSectorNonScalarCode, embedOut]
        · rintro ⟨δ, ⟨k, l⟩⟩ _ hne
          simp only [twoSectorNonScalarCode, embedOut]
          by_cases hδ : δ = γ
          · subst hδ
            by_cases hk : k = i'
            · subst hk
              have hl : j ≠ l := fun hl => hne (by rw [hl])
              simp [twoSectorEncoder, hl]
            · simp [hk]
          · simp [hδ]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hLHS, hRHS]
      by_cases hcond : α = γ ∧ β = γ ∧ i = i'
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp [twoSectorEncoder, mul_comm]
      · have h1 : twoSectorEncoder ((α, (i, r)), (β, (j', s))) ⟨γ, (i', j')⟩ = 0 := by
          simp [twoSectorEncoder, hcond]
        have h2 : twoSectorEncoder ((α, (i, r)), (β, (j, s))) ⟨γ, (i', j)⟩ = 0 := by
          simp [twoSectorEncoder, hcond]
        rw [h1, h2, mul_zero, zero_mul]
    have hctB : (mkB g)ᴴ = mkB (fun α => (g α)ᴴ) := by
      ext ⟨α, ⟨j, s⟩⟩ ⟨β, ⟨j', s'⟩⟩
      rw [Matrix.conjTranspose_apply]
      by_cases h1 : α = β ∧ s = s'
      · rcases h1 with ⟨rfl, rfl⟩; simp [mkB]
      · have h2 : ¬ (β = α ∧ s' = s) := fun hc => h1 ⟨hc.1.symm, hc.2.symm⟩
        simp [mkB, h1, h2]
    have hembedOut_ct : (embedOut (BulkIn := fun _ : Fin 2 => Fin 2) g)ᴴ =
        embedOut (BulkIn := fun _ : Fin 2 => Fin 2) (fun α => (g α)ᴴ) := by
      funext ⟨α, ⟨i, j⟩⟩ ⟨β, ⟨i', j'⟩⟩
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hi : i = i'
        · subst hi; simp [Matrix.conjTranspose_apply, embedOut]
        · simp [Matrix.conjTranspose_apply, embedOut, hi, Ne.symm hi]
      · simp [Matrix.conjTranspose_apply, embedOut, hαβ, Ne.symm hαβ]
    refine ⟨mkB g, hmulB g, ?_⟩
    rw [hctB, hembedOut_ct]
    exact hmulB (fun α => (g α)ᴴ)

theorem twoSectorNonScalarCode_areaCoeffs :
    twoSectorNonScalarCode.sectorAreaCoeff 0 = 0 ∧
    twoSectorNonScalarCode.sectorAreaCoeff 1 = Real.log 2 := by
  have h0_eq : twoSectorNonScalarCode.sectorBasisStateA 0 0 0 =
      MState.pure (Ket.basis ((0, (0, 0)) : TwoSectorBoundary)) := by
    apply MState.ext_m
    ext a₁ a₂
    unfold SubalgebraCode.sectorBasisStateA SubalgebraCode.boundaryStateA
    rw [pure_encode_eq_pure_ket]
    change (∑ b : TwoSectorBoundary,
        twoSectorEncoder (a₁, b) ⟨0, (0, 0)⟩ * star (twoSectorEncoder (a₂, b) ⟨0, (0, 0)⟩)) =
      (MState.pure (Ket.basis ((0, (0, 0)) : TwoSectorBoundary))).m a₁ a₂
    rcases a₁ with ⟨α₁, ⟨i₁, r₁⟩⟩
    rcases a₂ with ⟨α₂, ⟨i₂, r₂⟩⟩
    simp only [MState.pure_apply, Ket.basis, Ket.apply, twoSectorEncoder, Fintype.sum_prod_type]
    fin_cases α₁ <;> fin_cases i₁ <;> fin_cases r₁ <;>
      fin_cases α₂ <;> fin_cases i₂ <;> fin_cases r₂ <;>
      simp [Fin.sum_univ_two]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let d₁ : ProbDistribution TwoSectorBoundary :=
    ProbDistribution.mk'
      (fun a => if a = (1, (0, 0)) ∨ a = (1, (0, 1)) then (1 / 2 : ℝ) else 0)
      (fun a => by split_ifs <;> norm_num)
      (by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Prod.mk.injEq,
          Fin.reduceEq, and_true, true_and, false_and, or_false, false_or, ↓reduceIte]
        norm_num)
  have h1_eq : twoSectorNonScalarCode.sectorBasisStateA 1 0 0 = MState.ofClassical d₁ := by
    apply MState.ext_m
    ext a₁ a₂
    unfold SubalgebraCode.sectorBasisStateA SubalgebraCode.boundaryStateA
    rw [pure_encode_eq_pure_ket]
    change (∑ b : TwoSectorBoundary,
        twoSectorEncoder (a₁, b) ⟨1, (0, 0)⟩ * star (twoSectorEncoder (a₂, b) ⟨1, (0, 0)⟩)) =
      (MState.ofClassical d₁).m a₁ a₂
    rcases a₁ with ⟨α₁, ⟨i₁, r₁⟩⟩
    rcases a₂ with ⟨α₂, ⟨i₂, r₂⟩⟩
    simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
      d₁, ProbDistribution.mk'_coe, twoSectorEncoder, Fintype.sum_prod_type]
    fin_cases α₁ <;> fin_cases i₁ <;> fin_cases r₁ <;>
      fin_cases α₂ <;> fin_cases i₂ <;> fin_cases r₂ <;>
      simp [Fin.sum_univ_two, hsq]
  have hrec := twoSectorNonScalarCode_hasComplementaryRecovery
  have hc0 := (sectorAreaCoeff_eq_of_basis twoSectorNonScalarCode hrec 0 0 0).1
  have hc1 := (sectorAreaCoeff_eq_of_basis twoSectorNonScalarCode hrec 1 0 0).1
  refine ⟨?_, ?_⟩
  · rw [← hc0, h0_eq, Sᵥₙ_of_pure_zero]
  · rw [← hc1, h1_eq, Sᵥₙ_ofClassical]
    change ∑ a : TwoSectorBoundary, Real.negMulLog (d₁ a : ℝ) = Real.log 2
    have hloghalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, d₁,
      ProbDistribution.mk'_coe, Prod.mk.injEq, Fin.reduceEq, and_true, true_and, false_and,
      or_false, false_or, ↓reduceIte, Real.negMulLog_zero, add_zero, zero_add, hloghalf]
    ring

theorem twoSectorNonScalarCode_areaOperator_not_scalar :
    ¬ ∃ z : ℂ, twoSectorNonScalarCode.areaOperator.mat =
      z • (1 : Matrix TwoSectorCodeIdx TwoSectorCodeIdx ℂ) := by
  have hc := twoSectorNonScalarCode_areaCoeffs
  have hne : twoSectorNonScalarCode.sectorAreaCoeff 0 ≠
      twoSectorNonScalarCode.sectorAreaCoeff 1 := by
    rw [hc.1, hc.2]
    exact (Real.log_pos (by norm_num)).ne
  exact not_scalar_centerHerm_of_ne (Sector := Fin 2)
    (BulkIn := fun _ => Fin 2) (BulkOut := fun _ => Fin 2)
    twoSectorNonScalarCode.sectorAreaCoeff (α := (0 : Fin 2)) (β := (1 : Fin 2)) hne

private theorem twoSectorState0_sectorProb :
    (sectorProb twoSectorState0 0 : ℝ) = 1 ∧ (sectorProb twoSectorState0 1 : ℝ) = 0 := by
  constructor <;>
    simp [sectorProb, ProbDistribution.mk'_coe, twoSectorState0, MState.pure_apply,
      Ket.basis, Ket.apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem twoSectorState1_sectorProb :
    (sectorProb twoSectorState1 0 : ℝ) = 0 ∧ (sectorProb twoSectorState1 1 : ℝ) = 1 := by
  constructor <;>
    simp [sectorProb, ProbDistribution.mk'_coe, twoSectorState1, MState.pure_apply,
      Ket.basis, Ket.apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem twoSectorSuperpositionState_sectorProb :
    (sectorProb twoSectorSuperpositionState 0 : ℝ) = 1 / 2 ∧
    (sectorProb twoSectorSuperpositionState 1 : ℝ) = 1 / 2 := by
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (2 : ℝ)⁻¹ := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;>
    simp [sectorProb, ProbDistribution.mk'_coe, twoSectorSuperpositionState,
      twoSectorSuperpositionKet, MState.pure_apply, Ket.apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, hsq]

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
  have hc := twoSectorNonScalarCode_areaCoeffs
  have hp0 := twoSectorState0_sectorProb
  have hp1 := twoSectorState1_sectorProb
  have hps := twoSectorSuperpositionState_sectorProb
  have hexp0 : twoSectorState0.exp_val twoSectorNonScalarCode.areaOperator = 0 := by
    rw [SubalgebraCode.areaOperator, exp_val_centerHerm, Fin.sum_univ_two, hp0.1, hp0.2,
      hc.1, hc.2]
    ring
  have hexp1 : twoSectorState1.exp_val twoSectorNonScalarCode.areaOperator = Real.log 2 := by
    rw [SubalgebraCode.areaOperator, exp_val_centerHerm, Fin.sum_univ_two, hp1.1, hp1.2,
      hc.1, hc.2]
    ring
  have hne : twoSectorState0.exp_val twoSectorNonScalarCode.areaOperator ≠
      twoSectorState1.exp_val twoSectorNonScalarCode.areaOperator := by
    rw [hexp0, hexp1]
    exact (Real.log_pos (by norm_num)).ne
  have hexps : twoSectorSuperpositionState.exp_val twoSectorNonScalarCode.areaOperator =
      (1 / 2 : ℝ) * Real.log 2 := by
    rw [SubalgebraCode.areaOperator, exp_val_centerHerm, Fin.sum_univ_two, hps.1, hps.2,
      hc.1, hc.2]
    ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let d_sup : ProbDistribution (BulkInIdx (fun _ : Fin 2 => Fin 2)) :=
    ProbDistribution.mk'
      (fun q => if q = ⟨0, 0⟩ ∨ q = ⟨1, 0⟩ then (1 / 2 : ℝ) else 0)
      (fun q => by split_ifs <;> norm_num)
      (by
        rw [Fintype.sum_sigma]
        simp only [Fin.sum_univ_two, Fin.isValue, Sigma.mk.inj_iff, heq_eq_eq, Fin.reduceEq,
          and_true, true_and, false_and, or_false, false_or, ↓reduceIte]
        norm_num)
  have halg_sup : algStateIn twoSectorSuperpositionState = MState.ofClassical d_sup := by
    apply MState.ext_m
    ext ⟨α₁, i₁⟩ ⟨α₂, i₂⟩
    change algMatIn twoSectorSuperpositionState ⟨α₁, i₁⟩ ⟨α₂, i₂⟩ =
      (MState.ofClassical d_sup).m ⟨α₁, i₁⟩ ⟨α₂, i₂⟩
    simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
      d_sup, ProbDistribution.mk'_coe, algMatIn, twoSectorSuperpositionState,
      twoSectorSuperpositionKet, MState.pure_apply, Ket.apply]
    fin_cases α₁ <;> fin_cases i₁ <;> fin_cases α₂ <;> fin_cases i₂ <;>
      simp [hsq]
  have hS_alg : Sᵥₙ (algStateIn twoSectorSuperpositionState) = Real.log 2 := by
    rw [halg_sup, Sᵥₙ_ofClassical]
    change ∑ q : BulkInIdx (fun _ : Fin 2 => Fin 2), Real.negMulLog (d_sup q : ℝ) = Real.log 2
    have hloghalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [Fintype.sum_sigma]
    simp only [Fin.sum_univ_two, Fin.isValue, d_sup, ProbDistribution.mk'_coe,
      Sigma.mk.inj_iff, heq_eq_eq, Fin.reduceEq, and_true, true_and, false_and,
      or_false, false_or, ↓reduceIte, Real.negMulLog_zero, add_zero, hloghalf]
    ring
  have hS_A : Sᵥₙ (twoSectorNonScalarCode.boundaryStateA twoSectorSuperpositionState) =
      (3 / 2 : ℝ) * Real.log 2 := by
    have hRT := (complementaryRecovery_areaOperator_entropy_and_relative_entropy
      twoSectorNonScalarCode twoSectorNonScalarCode_hasComplementaryRecovery).2.2.1
      twoSectorSuperpositionState
    rw [hRT, hexps, hS_alg]
    ring
  exact ⟨hexp0, hexp1, hne, hexps, hS_alg, hS_A⟩

theorem twoSectorNonScalarCode_relative_entropy_witnesses :
    qRelativeEnt
      (twoSectorNonScalarCode.boundaryStateA twoSectorState0)
      (twoSectorNonScalarCode.boundaryStateA twoSectorSuperpositionState) =
      ENNReal.ofReal (Real.log 2) ∧
    qRelativeEnt
      (twoSectorNonScalarCode.boundaryStateA twoSectorState0)
      (twoSectorNonScalarCode.boundaryStateA twoSectorState1) = ⊤ := by
  have hJLMS := (complementaryRecovery_areaOperator_entropy_and_relative_entropy
    twoSectorNonScalarCode twoSectorNonScalarCode_hasComplementaryRecovery).2.2.2.2.2.1.1
  have hp0 := twoSectorState0_sectorProb
  have hp1 := twoSectorState1_sectorProb
  have hps := twoSectorSuperpositionState_sectorProb
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsec0_eq : sectorStateIn twoSectorState0 0 =
      sectorStateIn twoSectorSuperpositionState 0 := by
    apply MState.ext_m
    ext i₁ i₂
    have hpos0 : (0 : ℝ) < (sectorProb twoSectorState0 0 : ℝ) := by
      rw [hp0.1]; norm_num
    have hposs : (0 : ℝ) < (sectorProb twoSectorSuperpositionState 0 : ℝ) := by
      rw [hps.1]; norm_num
    simp only [sectorStateIn, hpos0, hposs, ↓reduceDIte, MState.m, HermitianMat.mat_mk,
      Matrix.smul_apply, smul_eq_mul, sectorBlockIn]
    rw [hp0.1, hps.1]
    change (((1 : ℝ)⁻¹ : ℝ) : ℂ) * algMatIn twoSectorState0 ⟨0, i₁⟩ ⟨0, i₂⟩ =
      (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * algMatIn twoSectorSuperpositionState ⟨0, i₁⟩ ⟨0, i₂⟩
    simp only [algMatIn, twoSectorState0, twoSectorSuperpositionState, twoSectorSuperpositionKet,
      MState.pure_apply, Ket.basis, Ket.apply]
    fin_cases i₁ <;> fin_cases i₂ <;> simp [hsq]
  have hcl_fin : qRelativeEnt
      (MState.ofClassical (sectorProb twoSectorState0))
      (MState.ofClassical (sectorProb twoSectorSuperpositionState)) =
      ENNReal.ofReal (Real.log 2) := by
    have hpd : (MState.ofClassical (sectorProb twoSectorSuperpositionState)).m.PosDef := by
      rw [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.posDef_diagonal_iff]
      intro α
      fin_cases α
      · change 0 < ((sectorProb twoSectorSuperpositionState 0 : ℝ) : ℂ)
        rw [hps.1]; exact Complex.zero_lt_real.mpr (by norm_num)
      · change 0 < ((sectorProb twoSectorSuperpositionState 1 : ℝ) : ℂ)
        rw [hps.2]; exact Complex.zero_lt_real.mpr (by norm_num)
    have hker : (MState.ofClassical (sectorProb twoSectorSuperpositionState)).M.ker ≤
        (MState.ofClassical (sectorProb twoSectorState0)).M.ker := by
      have := HermitianMat.nonSingular_of_posDef hpd
      rw [HermitianMat.nonSingular_ker_bot]
      exact bot_le
    unfold qRelativeEnt
    simp only [hker, ↓reduceIte]
    congr 1
    have hlog0 : (MState.ofClassical (sectorProb twoSectorState0)).M.log =
        HermitianMat.diagonal ℂ (fun α : Fin 2 => Real.log (sectorProb twoSectorState0 α : ℝ)) := by
      rw [MState.coe_ofClassical, HermitianMat.log, HermitianMat.cfc_diagonal]
      rfl
    have hlogs : (MState.ofClassical (sectorProb twoSectorSuperpositionState)).M.log =
        HermitianMat.diagonal ℂ
          (fun α : Fin 2 => Real.log (sectorProb twoSectorSuperpositionState α : ℝ)) := by
      rw [MState.coe_ofClassical, HermitianMat.log, HermitianMat.cfc_diagonal]
      rfl
    rw [hlog0, hlogs, HermitianMat.inner_eq_re_trace, MState.coe_ofClassical,
      HermitianMat.mat_sub, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
      HermitianMat.diagonal_mat, Matrix.mul_sub, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.trace_sub, Matrix.trace_diagonal,
      Matrix.trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      Fin.sum_univ_two, Fin.sum_univ_two, hp0.1, hp0.2, hps.1, hps.2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      one_mul, zero_mul, add_zero, Real.log_one, one_div, Real.log_inv]
    ring
  have hcl_top : qRelativeEnt
      (MState.ofClassical (sectorProb twoSectorState0))
      (MState.ofClassical (sectorProb twoSectorState1)) = ⊤ := by
    have hnotker : ¬ (MState.ofClassical (sectorProb twoSectorState1)).M.ker ≤
        (MState.ofClassical (sectorProb twoSectorState0)).M.ker := by
      intro hle
      let v : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)
      have hv1 : v ∈ (MState.ofClassical (sectorProb twoSectorState1)).M.ker := by
        rw [HermitianMat.mem_ker_iff_mulVec_zero]
        ext i
        simp only [MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.mulVec_diagonal, v,
          Pi.zero_apply]
        fin_cases i
        · simp [hp1.1]
        · simp
      have hv0 := (HermitianMat.mem_ker_iff_mulVec_zero _ _).mp (hle hv1)
      have h0 := congrFun hv0 0
      simp only [MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.mulVec_diagonal, v,
        ↓reduceIte, mul_one, Pi.zero_apply, hp0.1, Complex.ofReal_one] at h0
      exact one_ne_zero h0
    unfold qRelativeEnt
    simp only [hnotker, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [hJLMS twoSectorState0 twoSectorSuperpositionState,
      algebraicRelativeEntIn_eq_classical_add_avg, hcl_fin, Fin.sum_univ_two,
      hp0.1, hp0.2, hsec0_eq, (qRelativeEnt_zero_iff _ _).mpr rfl]
    simp
  · rw [hJLMS twoSectorState0 twoSectorState1,
      algebraicRelativeEntIn_eq_classical_add_avg, hcl_top, top_add]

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
  have hIn : oneSidedCode.ReconstructsIn := by
    rintro O ⟨f, rfl⟩
    let mkA : (∀ _ : Unit, Matrix (Fin 2) (Fin 2) ℂ) →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun h p q =>
      if p.2 = q.2 then h () p.1 q.1 else 0
    have hmul : ∀ h : ∀ _ : Unit, Matrix (Fin 2) (Fin 2) ℂ,
        (mkA h ⊗ₖ (1 : Matrix Unit Unit ℂ)) * oneSidedCode.V =
          oneSidedCode.V * embedIn (BulkOut := fun _ : Unit => Fin 2) h := by
      intro h
      ext ⟨⟨i, j⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨i', j'⟩⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single ((i', j'), ())]
      · rw [Finset.sum_eq_single
            (⟨(), (i, j')⟩ : CodeIdx (fun _ : Unit => Fin 2) (fun _ : Unit => Fin 2))]
        · rw [Matrix.kronecker_apply, Matrix.one_apply]
          simp only [oneSidedCode, mkA, embedIn, ↓reduceDIte, ↓reduceIte, mul_one]
          by_cases hj : j = j' <;> simp [hj]
        · rintro ⟨⟨⟩, ⟨k, l⟩⟩ _ hne
          simp only [oneSidedCode, embedIn, ↓reduceDIte]
          by_cases hl : l = j'
          · subst hl
            have hk : i ≠ k := fun hk => hne (by rw [hk])
            simp [hk]
          · simp [hl]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rintro ⟨⟨k, l⟩, ⟨⟩⟩ _ hne
        rw [Matrix.kronecker_apply, Matrix.one_apply]
        simp only [oneSidedCode, mkA]
        have hkl : (k, l) ≠ (i', j') := fun h1 => hne (by cases h1; rfl)
        simp [hkl]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hct : (mkA f)ᴴ = mkA (fun u => (f u)ᴴ) := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      rw [Matrix.conjTranspose_apply]
      by_cases hj : j = j'
      · subst hj; simp [mkA]
      · simp [mkA, hj, Ne.symm hj]
    refine ⟨mkA f, hmul f, ?_⟩
    rw [hct, embedIn_conjTranspose]
    exact hmul (fun u => (f u)ᴴ)
  have hNotOut : ¬ oneSidedCode.ReconstructsOut := by
    intro hOut
    let g : ∀ _ : Unit, Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ => Matrix.diagonal (fun j => if j = 0 then (1 : ℂ) else 0)
    obtain ⟨O_Abar, h1, _⟩ := hOut (embedOut (BulkIn := fun _ : Unit => Fin 2) g) ⟨g, rfl⟩
    have e0 := congrFun₂ h1 ((0, 0), ()) ⟨(), (0, 0)⟩
    have e1 := congrFun₂ h1 ((0, 1), ()) ⟨(), (0, 1)⟩
    rw [Matrix.mul_apply, Matrix.mul_apply] at e0 e1
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma,
      Finset.univ_unique, Finset.sum_singleton, Matrix.kronecker_apply, Matrix.one_apply,
      oneSidedCode, embedOut, ↓reduceDIte, g, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_true, and_false,
      ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at e0 e1
    have h01 : (1 : ℂ) = 0 := e0.symm.trans e1
    norm_num at h01
  have hNotComp : ¬ oneSidedCode.HasComplementaryRecovery := fun h => hNotOut h.2
  have heq := harlow_theorem_1_1_equivalence oneSidedCode
  have hNotRT : ¬ oneSidedCode.HasAreaOperatorEntropySplit := fun h => hNotComp (heq.1.mpr h)
  have hNotJLMS : ¬ oneSidedCode.HasRelativeEntropyEquality := fun h => hNotComp (heq.2.2.mpr h)
  exact ⟨hIn, hNotOut, hNotComp, hNotRT, hNotJLMS⟩

end OneSidedNegativeControl

assert_no_sorry isInCommutant_iff_commutes
assert_no_sorry isInBulkAlgebra_iff_commutes
assert_no_sorry isInCenter_iff
assert_no_sorry not_scalar_centerHerm_of_ne
assert_no_sorry exp_val_centerHerm
assert_no_sorry algebraicEntropyIn_eq_shannon_add_avg
assert_no_sorry algebraicEntropyOut_eq_shannon_add_avg
assert_no_sorry algebraicRelativeEntIn_eq_classical_add_avg
assert_no_sorry algebraicRelativeEntOut_eq_classical_add_avg
assert_no_sorry reconstructsIn_iff_compressesOutToCommutant
assert_no_sorry reconstructsOut_iff_compressesInToAlgebra
assert_no_sorry sectorAreaCoeff_eq_of_basis
assert_no_sorry complementaryRecovery_areaOperator_entropy_and_relative_entropy
assert_no_sorry areaOperator_forced_central_and_nonneg
assert_no_sorry harlow_theorem_1_1_equivalence
assert_no_sorry threeQutritSubalgebraCode_hasComplementaryRecovery
assert_no_sorry threeQutritSubalgebraCode_boundaryStateA
assert_no_sorry threeQutritSubalgebraCode_boundaryStateAbar
assert_no_sorry threeQutritSubalgebraCode_areaCoeff
assert_no_sorry threeQutrit_entropy_and_relative_entropy_from_general
assert_no_sorry twoSectorNonScalarCode_hasComplementaryRecovery
assert_no_sorry twoSectorNonScalarCode_areaCoeffs
assert_no_sorry twoSectorNonScalarCode_areaOperator_not_scalar
assert_no_sorry twoSectorNonScalarCode_state_dependent_area_and_mixing
assert_no_sorry twoSectorNonScalarCode_relative_entropy_witnesses
assert_no_sorry oneSidedCode_reconstructsIn_but_fails_complementary_rt_jlms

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
assert_pure_kernel isInCommutant_iff_commutes
assert_pure_kernel isInBulkAlgebra_iff_commutes
assert_pure_kernel isInCenter_iff
assert_pure_kernel not_scalar_centerHerm_of_ne
assert_pure_kernel exp_val_centerHerm
assert_pure_kernel algebraicEntropyIn_eq_shannon_add_avg
assert_pure_kernel algebraicEntropyOut_eq_shannon_add_avg
assert_pure_kernel algebraicRelativeEntIn_eq_classical_add_avg
assert_pure_kernel algebraicRelativeEntOut_eq_classical_add_avg
assert_pure_kernel reconstructsIn_iff_compressesOutToCommutant
assert_pure_kernel reconstructsOut_iff_compressesInToAlgebra
assert_pure_kernel sectorAreaCoeff_eq_of_basis
assert_pure_kernel complementaryRecovery_areaOperator_entropy_and_relative_entropy
assert_pure_kernel areaOperator_forced_central_and_nonneg
assert_pure_kernel harlow_theorem_1_1_equivalence
assert_pure_kernel threeQutritSubalgebraCode_hasComplementaryRecovery
assert_pure_kernel threeQutritSubalgebraCode_boundaryStateA
assert_pure_kernel threeQutritSubalgebraCode_boundaryStateAbar
assert_pure_kernel threeQutritSubalgebraCode_areaCoeff
assert_pure_kernel threeQutrit_entropy_and_relative_entropy_from_general
assert_pure_kernel twoSectorNonScalarCode_hasComplementaryRecovery
assert_pure_kernel twoSectorNonScalarCode_areaCoeffs
assert_pure_kernel twoSectorNonScalarCode_areaOperator_not_scalar
assert_pure_kernel twoSectorNonScalarCode_state_dependent_area_and_mixing
assert_pure_kernel twoSectorNonScalarCode_relative_entropy_witnesses
assert_pure_kernel oneSidedCode_reconstructsIn_but_fails_complementary_rt_jlms

assert_statement_coupled isInCommutant_iff_commutes
  [IsInCommutant, IsInBulkAlgebra]
assert_statement_coupled isInBulkAlgebra_iff_commutes
  [IsInBulkAlgebra, IsInCommutant]
assert_statement_coupled isInCenter_iff
  [IsInCenter, IsInBulkAlgebra, IsInCommutant]
assert_statement_coupled not_scalar_centerHerm_of_ne
  [centerHerm]
assert_statement_coupled exp_val_centerHerm
  [centerHerm, sectorProb, MState.exp_val]
assert_statement_coupled algebraicEntropyIn_eq_shannon_add_avg
  [algStateIn, sectorProb, sectorStateIn, Sᵥₙ, Hₛ]
assert_statement_coupled algebraicEntropyOut_eq_shannon_add_avg
  [algStateOut, sectorProb, sectorStateOut, Sᵥₙ, Hₛ]
assert_statement_coupled algebraicRelativeEntIn_eq_classical_add_avg
  [algStateIn, sectorProb, sectorStateIn, qRelativeEnt]
assert_statement_coupled algebraicRelativeEntOut_eq_classical_add_avg
  [algStateOut, sectorProb, sectorStateOut, qRelativeEnt]
assert_statement_coupled reconstructsIn_iff_compressesOutToCommutant
  [SubalgebraCode.ReconstructsIn, SubalgebraCode.CompressesOutToCommutant]
assert_statement_coupled reconstructsOut_iff_compressesInToAlgebra
  [SubalgebraCode.ReconstructsOut, SubalgebraCode.CompressesInToAlgebra]
assert_statement_coupled sectorAreaCoeff_eq_of_basis
  [SubalgebraCode.HasComplementaryRecovery, SubalgebraCode.sectorBasisStateA,
    SubalgebraCode.sectorAreaCoeff, SubalgebraCode.boundaryStateAbar, Sᵥₙ]
assert_statement_coupled complementaryRecovery_areaOperator_entropy_and_relative_entropy
  [SubalgebraCode.HasComplementaryRecovery, SubalgebraCode.areaOperator,
    SubalgebraCode.boundaryStateA, SubalgebraCode.boundaryStateAbar,
    SubalgebraCode.HasRelativeEntropyEquality, algStateIn, algStateOut, Sᵥₙ]
assert_statement_coupled areaOperator_forced_central_and_nonneg
  [SubalgebraCode.HasComplementaryRecovery, SubalgebraCode.areaOperator,
    SubalgebraCode.boundaryStateA, SubalgebraCode.boundaryStateAbar,
    IsInCenter, algStateIn, algStateOut, Sᵥₙ]
assert_statement_coupled harlow_theorem_1_1_equivalence
  [SubalgebraCode.HasComplementaryRecovery, SubalgebraCode.HasAreaOperatorEntropySplit,
    SubalgebraCode.HasRelativeEntropyEquality]
assert_statement_coupled threeQutritSubalgebraCode_hasComplementaryRecovery
  [threeQutritSubalgebraCode, SubalgebraCode.HasComplementaryRecovery]
assert_statement_coupled threeQutritSubalgebraCode_boundaryStateA
  [threeQutritSubalgebraCode, liftQutritState, SubalgebraCode.boundaryStateA,
    ThreeQutritBulkEntropy.reduced]
assert_statement_coupled threeQutritSubalgebraCode_boundaryStateAbar
  [threeQutritSubalgebraCode, liftQutritState, SubalgebraCode.boundaryStateAbar,
    ThreeQutritBulkEntropy.reduced]
assert_statement_coupled threeQutritSubalgebraCode_areaCoeff
  [threeQutritSubalgebraCode, SubalgebraCode.sectorAreaCoeff]
assert_statement_coupled threeQutrit_entropy_and_relative_entropy_from_general
  [ThreeQutritBulkEntropy.reduced, Sᵥₙ, qRelativeEnt]
assert_statement_coupled twoSectorNonScalarCode_hasComplementaryRecovery
  [twoSectorNonScalarCode, SubalgebraCode.HasComplementaryRecovery]
assert_statement_coupled twoSectorNonScalarCode_areaCoeffs
  [twoSectorNonScalarCode, SubalgebraCode.sectorAreaCoeff]
assert_statement_coupled twoSectorNonScalarCode_areaOperator_not_scalar
  [twoSectorNonScalarCode, SubalgebraCode.areaOperator]
assert_statement_coupled twoSectorNonScalarCode_state_dependent_area_and_mixing
  [twoSectorNonScalarCode, SubalgebraCode.areaOperator, twoSectorState0,
    twoSectorState1, twoSectorSuperpositionState, algStateIn, Sᵥₙ]
assert_statement_coupled twoSectorNonScalarCode_relative_entropy_witnesses
  [twoSectorNonScalarCode, SubalgebraCode.boundaryStateA, twoSectorState0,
    twoSectorState1, twoSectorSuperpositionState, qRelativeEnt]
assert_statement_coupled oneSidedCode_reconstructsIn_but_fails_complementary_rt_jlms
  [oneSidedCode, SubalgebraCode.ReconstructsIn, SubalgebraCode.ReconstructsOut,
    SubalgebraCode.HasComplementaryRecovery, SubalgebraCode.HasAreaOperatorEntropySplit,
    SubalgebraCode.HasRelativeEntropyEquality]

end PhysProof.OperatorAlgebraAreaOperator
