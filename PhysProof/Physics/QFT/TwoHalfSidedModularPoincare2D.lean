import PhysProof.Physics.QFT.HalfSidedModularTranslation
import PhysProof.Physics.QFT.ChiralCurrentHalfLine
import PhysProof.Physics.QFT.Reconstruction.JointSpectrum

/-! Two Half-Sided Modular Inclusions — Assumes commuting shifts for 2D (not 4D) Poincare symmetry and E>=|P|, with free-scalar witness and non-commuting chiral control; does not explain why nature has such algebras. -/

namespace PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D

open Filter Function MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
open PhysProof.Physics.QFT.HalfSidedModularTranslation
open PhysProof.Physics.QFT.ChiralCurrentHalfLine
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

universe u

section Poincare2DGroup

def boost2D (lam : ℝ) (tx : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh lam * tx.1 + Real.sinh lam * tx.2,
   Real.sinh lam * tx.1 + Real.cosh lam * tx.2)

private theorem boost2D_zero (tx : ℝ × ℝ) : boost2D 0 tx = tx := by
  ext <;> simp [boost2D]

private theorem boost2D_add (lam₁ lam₂ : ℝ) (tx : ℝ × ℝ) :
    boost2D (lam₁ + lam₂) tx = boost2D lam₁ (boost2D lam₂ tx) := by
  ext <;> simp [boost2D, Real.cosh_add, Real.sinh_add] <;> ring

private theorem boost2D_map_add (lam t₁ x₁ t₂ x₂ : ℝ) :
    boost2D lam (t₁ + t₂, x₁ + x₂) =
      ((boost2D lam (t₁, x₁)).1 + (boost2D lam (t₂, x₂)).1,
       (boost2D lam (t₁, x₁)).2 + (boost2D lam (t₂, x₂)).2) := by
  ext <;> simp [boost2D] <;> ring

private theorem boost2D_map_zero (lam : ℝ) : boost2D lam (0, 0) = (0, 0) := by
  ext <;> simp [boost2D]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Poincare2D where
  t : ℝ
  x : ℝ
  rapidity : ℝ

private theorem poincare2D_ext {g₁ g₂ : Poincare2D}
    (ht : g₁.t = g₂.t) (hx : g₁.x = g₂.x) (hr : g₁.rapidity = g₂.rapidity) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr

scoped instance : Group Poincare2D where
  one := ⟨0, 0, 0⟩
  mul g₁ g₂ :=
    ⟨g₁.t + (boost2D g₁.rapidity (g₂.t, g₂.x)).1,
     g₁.x + (boost2D g₁.rapidity (g₂.t, g₂.x)).2,
     g₁.rapidity + g₂.rapidity⟩
  inv g :=
    ⟨-(boost2D (-g.rapidity) (g.t, g.x)).1,
     -(boost2D (-g.rapidity) (g.t, g.x)).2,
     -g.rapidity⟩
  mul_assoc g₁ g₂ g₃ := by
    apply poincare2D_ext
    · change g₁.t + (boost2D g₁.rapidity (g₂.t, g₂.x)).1 +
          (boost2D (g₁.rapidity + g₂.rapidity) (g₃.t, g₃.x)).1 =
        g₁.t + (boost2D g₁.rapidity
          (g₂.t + (boost2D g₂.rapidity (g₃.t, g₃.x)).1,
           g₂.x + (boost2D g₂.rapidity (g₃.t, g₃.x)).2)).1
      rw [boost2D_add, boost2D_map_add]
      ring
    · change g₁.x + (boost2D g₁.rapidity (g₂.t, g₂.x)).2 +
          (boost2D (g₁.rapidity + g₂.rapidity) (g₃.t, g₃.x)).2 =
        g₁.x + (boost2D g₁.rapidity
          (g₂.t + (boost2D g₂.rapidity (g₃.t, g₃.x)).1,
           g₂.x + (boost2D g₂.rapidity (g₃.t, g₃.x)).2)).2
      rw [boost2D_add, boost2D_map_add]
      ring
    · exact add_assoc g₁.rapidity g₂.rapidity g₃.rapidity
  one_mul g := by
    apply poincare2D_ext
    · change 0 + (boost2D 0 (g.t, g.x)).1 = g.t
      rw [boost2D_zero, zero_add]
    · change 0 + (boost2D 0 (g.t, g.x)).2 = g.x
      rw [boost2D_zero, zero_add]
    · exact zero_add g.rapidity
  mul_one g := by
    apply poincare2D_ext
    · change g.t + (boost2D g.rapidity (0, 0)).1 = g.t
      rw [boost2D_map_zero, add_zero]
    · change g.x + (boost2D g.rapidity (0, 0)).2 = g.x
      rw [boost2D_map_zero, add_zero]
    · exact add_zero g.rapidity
  inv_mul_cancel g := by
    apply poincare2D_ext
    · change -(boost2D (-g.rapidity) (g.t, g.x)).1 +
          (boost2D (-g.rapidity) (g.t, g.x)).1 = 0
      ring
    · change -(boost2D (-g.rapidity) (g.t, g.x)).2 +
          (boost2D (-g.rapidity) (g.t, g.x)).2 = 0
      ring
    · exact neg_add_cancel g.rapidity

scoped instance : TopologicalSpace Poincare2D :=
  TopologicalSpace.induced (fun g : Poincare2D => (g.t, g.x, g.rapidity)) inferInstance

private theorem continuous_poincare2D_mk {X : Type*} [TopologicalSpace X]
    {f₁ f₂ f₃ : X → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun y => (⟨f₁ y, f₂ y, f₃ y⟩ : Poincare2D)) :=
  continuous_induced_rng.mpr (h₁.prodMk (h₂.prodMk h₃))

end Poincare2DGroup

section RepresentationsAndSpectrum2D

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Poincare2DRep (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  rep : Poincare2D → UnitaryOp H
  map_one : rep 1 = UnitaryOp.one
  map_mul : ∀ g₁ g₂ : Poincare2D,
    (rep (g₁ * g₂)).toClm = (rep g₁).toClm * (rep g₂).toClm
  strong_continuity : ∀ ψ : H, Continuous (fun g : Poincare2D => (rep g).toClm ψ)

def Poincare2DRep.translationRay (R : Poincare2DRep H) (t x : ℝ) :
    StronglyContUnitaryGroup H where
  U s := R.rep ⟨s * t, s * x, 0⟩
  map_zero := by
    have h0 : (⟨0 * t, 0 * x, 0⟩ : Poincare2D) = 1 :=
      poincare2D_ext (zero_mul t) (zero_mul x) rfl
    rw [h0, R.map_one]
  map_add s₁ s₂ := by
    have hmul : (⟨(s₁ + s₂) * t, (s₁ + s₂) * x, 0⟩ : Poincare2D) =
        (⟨s₁ * t, s₁ * x, 0⟩ : Poincare2D) * ⟨s₂ * t, s₂ * x, 0⟩ := by
      apply poincare2D_ext
      · change (s₁ + s₂) * t = s₁ * t + (boost2D 0 (s₂ * t, s₂ * x)).1
        rw [boost2D_zero]; ring
      · change (s₁ + s₂) * x = s₁ * x + (boost2D 0 (s₂ * t, s₂ * x)).2
        rw [boost2D_zero]; ring
      · change (0 : ℝ) = 0 + 0; ring
    rw [hmul, R.map_mul]
    rfl
  strong_continuity ψ :=
    (R.strong_continuity ψ).comp
      (continuous_poincare2D_mk (continuous_id.mul continuous_const)
        (continuous_id.mul continuous_const) continuous_const)

def Poincare2DRep.timeGroup (R : Poincare2DRep H) : StronglyContUnitaryGroup H :=
  R.translationRay 1 0

def Poincare2DRep.spaceGroup (R : Poincare2DRep H) : StronglyContUnitaryGroup H :=
  R.translationRay 0 1

def Poincare2DRep.boostGroup (R : Poincare2DRep H) : StronglyContUnitaryGroup H where
  U lam := R.rep ⟨0, 0, lam⟩
  map_zero := R.map_one
  map_add lam₁ lam₂ := by
    have hmul : (⟨0, 0, lam₁ + lam₂⟩ : Poincare2D) =
        (⟨0, 0, lam₁⟩ : Poincare2D) * ⟨0, 0, lam₂⟩ := by
      apply poincare2D_ext
      · change (0 : ℝ) = 0 + (boost2D lam₁ (0, 0)).1
        rw [boost2D_map_zero, add_zero]
      · change (0 : ℝ) = 0 + (boost2D lam₁ (0, 0)).2
        rw [boost2D_map_zero, add_zero]
      · rfl
    rw [hmul, R.map_mul]
    rfl
  strong_continuity ψ :=
    (R.strong_continuity ψ).comp
      (continuous_poincare2D_mk continuous_const continuous_const continuous_id)

def forwardLightCone2D : Set (ℝ × ℝ) :=
  { p | |p.2| ≤ p.1 }

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure BorelPVM2 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : ∀ S : Set (ℝ × ℝ), MeasurableSet S → OrthogonalProjection H
  proj_empty : proj ∅ MeasurableSet.empty = OrthogonalProjection.zero
  proj_univ : proj Set.univ MeasurableSet.univ = OrthogonalProjection.id
  proj_inter : ∀ (S T : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hT : MeasurableSet T),
    (proj (S ∩ T) (hS.inter hT)).toClm = (proj S hS).toClm.comp (proj T hT).toClm
  proj_iUnion_disjoint : ∀ (f : ℕ → Set (ℝ × ℝ)) (hf : ∀ i, MeasurableSet (f i)),
    Pairwise (Disjoint on f) →
    ∀ (x : H), Filter.Tendsto
      (fun n => Finset.sum (Finset.range n) (fun i => (proj (f i) (hf i)).toClm x))
      Filter.atTop (nhds ((proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x))

private theorem BorelPVM2.proj_congr (E2 : BorelPVM2 H) {S T : Set (ℝ × ℝ)}
    (h : S = T) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    E2.proj S hS = E2.proj T hT := by
  subst h; rfl

def BorelPVM2.marginalEnergy (E2 : BorelPVM2 H) : BorelPVM H where
  proj S hS := E2.proj (Prod.fst ⁻¹' S) (hS.preimage measurable_fst)
  proj_empty :=
    (E2.proj_congr Set.preimage_empty _ MeasurableSet.empty).trans E2.proj_empty
  proj_univ :=
    (E2.proj_congr Set.preimage_univ _ MeasurableSet.univ).trans E2.proj_univ
  proj_inter S T hS hT := by
    rw [E2.proj_congr Set.preimage_inter
      ((hS.inter hT).preimage measurable_fst)
      ((hS.preimage measurable_fst).inter (hT.preimage measurable_fst))]
    exact E2.proj_inter _ _ _ _
  proj_iUnion_disjoint f hf hdisj x := by
    have hdisjP : Pairwise (Disjoint on fun i => (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' f i) :=
      fun i j hij => (hdisj hij).preimage _
    have h := E2.proj_iUnion_disjoint _ (fun i => (hf i).preimage measurable_fst) hdisjP x
    rwa [E2.proj_congr Set.preimage_iUnion.symm
      (MeasurableSet.iUnion fun i => (hf i).preimage measurable_fst)
      ((MeasurableSet.iUnion hf).preimage measurable_fst)] at h

def BorelPVM2.marginalMomentum (E2 : BorelPVM2 H) : BorelPVM H where
  proj S hS := E2.proj (Prod.snd ⁻¹' S) (hS.preimage measurable_snd)
  proj_empty :=
    (E2.proj_congr Set.preimage_empty _ MeasurableSet.empty).trans E2.proj_empty
  proj_univ :=
    (E2.proj_congr Set.preimage_univ _ MeasurableSet.univ).trans E2.proj_univ
  proj_inter S T hS hT := by
    rw [E2.proj_congr Set.preimage_inter
      ((hS.inter hT).preimage measurable_snd)
      ((hS.preimage measurable_snd).inter (hT.preimage measurable_snd))]
    exact E2.proj_inter _ _ _ _
  proj_iUnion_disjoint f hf hdisj x := by
    have hdisjP : Pairwise (Disjoint on fun i => (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' f i) :=
      fun i j hij => (hdisj hij).preimage _
    have h := E2.proj_iUnion_disjoint _ (fun i => (hf i).preimage measurable_snd) hdisjP x
    rwa [E2.proj_congr Set.preimage_iUnion.symm
      (MeasurableSet.iUnion fun i => (hf i).preimage measurable_snd)
      ((MeasurableSet.iUnion hf).preimage measurable_snd)] at h

def SatisfiesSpectrumCondition2D (R : Poincare2DRep H) : Prop :=
  ∃ E2 : BorelPVM2 H,
    BorelPVM.stoneGroupB E2.marginalEnergy = R.timeGroup ∧
    BorelPVM.stoneGroupB E2.marginalMomentum = R.spaceGroup ∧
    (∀ (S : Set (ℝ × ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightCone2Dᶜ →
      E2.proj S hS = OrthogonalProjection.zero) ∧
    (∀ t x : ℝ, |x| ≤ t → HasPositiveGenerator (R.translationRay t x))

end RepresentationsAndSpectrum2D

section TwoHalfSidedModularDefinitions

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure PosHalfSidedModularInclusion (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : VonNeumannAlgebra H
  N : VonNeumannAlgebra H
  subalgebra : N ≤ M
  xi : H
  norm_xi : ‖xi‖ = 1
  cyclic_N : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a xi = h}
  separating_M : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0
  half_sided_pos : ∀ t : ℝ, 0 ≤ t → ∀ a : H →L[ℂ] H, a ∈ N →
    ({ M := M
       xi := xi
       norm_xi := norm_xi
       cyclic := cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, subalgebra hb, rfl⟩)
       separating := separating_M } :
      CyclicSeparatingData H).toStandardModularData.sigma t a ∈ N

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def PosHalfSidedModularInclusion.dataM (I : PosHalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.M
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, I.subalgebra hb, rfl⟩)
  separating := I.separating_M

def PosHalfSidedModularInclusion.dataN (I : PosHalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.N
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N
  separating a ha h0 := I.separating_M a (I.subalgebra ha) h0

def PosHalfSidedModularInclusion.modM (I : PosHalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataM.toStandardModularData

def PosHalfSidedModularInclusion.modN (I : PosHalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataN.toStandardModularData

def PosHalfSidedModularInclusion.IsProper (I : PosHalfSidedModularInclusion H) : Prop :=
  I.N ≠ I.M

def IsPosBorchersTranslation (I : PosHalfSidedModularInclusion H)
    (U : StronglyContUnitaryGroup H) : Prop :=
  HasPositiveGenerator U ∧
  (∀ s : ℝ, (U.U s).toClm I.xi = I.xi) ∧
  (∀ t s : ℝ,
    I.modM.D.unitary t * (U.U s).toClm * I.modM.D.unitary (-t) =
      (U.U (Real.exp (2 * Real.pi * t) * s)).toClm) ∧
  (∀ t s : ℝ,
    I.modN.D.unitary t * (U.U s).toClm * I.modN.D.unitary (-t) =
      (U.U (Real.exp (2 * Real.pi * t) * s)).toClm) ∧
  (∀ (s : ℝ) (x : H), I.modM.J ((U.U s).toClm (I.modM.J x)) = (U.U (-s)).toClm x) ∧
  (∀ (s : ℝ) (x : H), I.modN.J ((U.U s).toClm (I.modN.J x)) = (U.U (-s)).toClm x) ∧
  (∀ t : ℝ,
    (U.U (Real.exp (2 * Real.pi * t) - 1)).toClm =
      I.modN.D.unitary t * I.modM.D.unitary (-t)) ∧
  (∀ t : ℝ,
    I.modN.D.unitary t = (U.U (-1)).toClm * I.modM.D.unitary t * (U.U 1).toClm) ∧
  (∀ x : H, (U.U (-2)).toClm x = I.modN.J (I.modM.J x)) ∧
  (∀ a : H →L[ℂ] H, a ∈ I.N ↔ (U.U 1).toClm * a * (U.U (-1)).toClm ∈ I.M) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ a : H →L[ℂ] H, a ∈ I.M →
    (U.U (-s)).toClm * a * (U.U s).toClm ∈ I.M)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TwoHalfSidedModularInclusions (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : VonNeumannAlgebra H
  N_neg : VonNeumannAlgebra H
  N_pos : VonNeumannAlgebra H
  sub_neg : N_neg ≤ M
  sub_pos : N_pos ≤ M
  xi : H
  norm_xi : ‖xi‖ = 1
  cyclic_neg : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N_neg ∧ a xi = h}
  cyclic_pos : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N_pos ∧ a xi = h}
  separating_M : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0
  half_sided_neg : ∀ t : ℝ, t ≤ 0 → ∀ a : H →L[ℂ] H, a ∈ N_neg →
    ({ M := M
       xi := xi
       norm_xi := norm_xi
       cyclic := cyclic_neg.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, sub_neg hb, rfl⟩)
       separating := separating_M } :
      CyclicSeparatingData H).toStandardModularData.sigma t a ∈ N_neg
  half_sided_pos : ∀ t : ℝ, 0 ≤ t → ∀ a : H →L[ℂ] H, a ∈ N_pos →
    ({ M := M
       xi := xi
       norm_xi := norm_xi
       cyclic := cyclic_pos.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, sub_pos hb, rfl⟩)
       separating := separating_M } :
      CyclicSeparatingData H).toStandardModularData.sigma t a ∈ N_pos

def TwoHalfSidedModularInclusions.toNegInclusion
    (P : TwoHalfSidedModularInclusions H) : HalfSidedModularInclusion H where
  M := P.M
  N := P.N_neg
  subalgebra := P.sub_neg
  xi := P.xi
  norm_xi := P.norm_xi
  cyclic_N := P.cyclic_neg
  separating_M := P.separating_M
  half_sided_neg := P.half_sided_neg

def TwoHalfSidedModularInclusions.toPosInclusion
    (P : TwoHalfSidedModularInclusions H) : PosHalfSidedModularInclusion H where
  M := P.M
  N := P.N_pos
  subalgebra := P.sub_pos
  xi := P.xi
  norm_xi := P.norm_xi
  cyclic_N := P.cyclic_pos
  separating_M := P.separating_M
  half_sided_pos := P.half_sided_pos

def TwoHalfSidedModularInclusions.modM
    (P : TwoHalfSidedModularInclusions H) : StandardModularData H :=
  P.toNegInclusion.modM

def BorchersShiftsCommute (P : TwoHalfSidedModularInclusions H) : Prop :=
  ∀ U_neg U_pos : StronglyContUnitaryGroup H,
    IsBorchersTranslation P.toNegInclusion U_neg →
    IsPosBorchersTranslation P.toPosInclusion U_pos →
    ∀ a b : ℝ, (U_neg.U a).toClm * (U_pos.U b).toClm = (U_pos.U b).toClm * (U_neg.U a).toClm

def IsModularPoincare2DRep (P : TwoHalfSidedModularInclusions H)
    (U_neg U_pos : StronglyContUnitaryGroup H) (R : Poincare2DRep H) : Prop :=
  IsBorchersTranslation P.toNegInclusion U_neg ∧
  IsPosBorchersTranslation P.toPosInclusion U_pos ∧
  (∀ g : Poincare2D, (R.rep g).toClm P.xi = P.xi) ∧
  (∀ t : ℝ, (R.rep ⟨0, 0, -2 * Real.pi * t⟩).toClm = P.modM.D.unitary t) ∧
  (∀ s : ℝ, (R.rep ⟨s, s, 0⟩).toClm = (U_neg.U s).toClm) ∧
  (∀ s : ℝ, (R.rep ⟨s, -s, 0⟩).toClm = (U_pos.U s).toClm) ∧
  (∀ (g : Poincare2D) (ψ : H),
    P.modM.J ((R.rep g).toClm (P.modM.J ψ)) =
      (R.rep ⟨-g.t, -g.x, g.rapidity⟩).toClm ψ) ∧
  (∀ a : H →L[ℂ] H, a ∈ P.N_neg ↔
    (R.rep ⟨-1, -1, 0⟩).toClm * a * (R.rep ⟨1, 1, 0⟩).toClm ∈ P.M) ∧
  (∀ a : H →L[ℂ] H, a ∈ P.N_pos ↔
    (R.rep ⟨1, -1, 0⟩).toClm * a * (R.rep ⟨-1, 1, 0⟩).toClm ∈ P.M) ∧
  (∀ g : Poincare2D, |g.t| ≤ g.x → ∀ a : H →L[ℂ] H, a ∈ P.M →
    (R.rep g).toClm * a * (R.rep g⁻¹).toClm ∈ P.M) ∧
  SatisfiesSpectrumCondition2D R

end TwoHalfSidedModularDefinitions

section ConcreteModels

def pastNullRightShift (b : ℝ) : MinkowskiSpace := ![-b, b, 0, 0]

private def poincTrans' (v : MinkowskiSpace) : PoincareCover := (v, 1)

private def poincBoost' (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem boostX_pastNullRightShift (s b : ℝ) :
    boostX s (pastNullRightShift b) = pastNullRightShift (Real.exp (-s) * b) := by
  ext i
  fin_cases i <;> simp [boostX, pastNullRightShift, Real.cosh_eq, Real.sinh_eq] <;> ring

private theorem poincare_xBoost_conj_pastNullShift (s b : ℝ) :
    poincBoost' s * poincTrans' (pastNullRightShift b) =
      poincTrans' (pastNullRightShift (Real.exp (-s) * b)) * poincBoost' s := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) +
        lorentzAction (sl2c_to_lorentz (xBoost s)) (pastNullRightShift b) =
      pastNullRightShift (Real.exp (-s) * b) +
        lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0
    rw [zero_add, lorentzAction_xBoost, boostX_pastNullRightShift]
    change pastNullRightShift (Real.exp (-s) * b) =
      pastNullRightShift (Real.exp (-s) * b) + (sl2c_to_lorentz (1 : SL2C)).val.mulVec 0
    rw [Matrix.mulVec_zero, add_zero]
  · change xBoost s * 1 = 1 * xBoost s
    simp

private theorem shiftedWedgeVN_vacuum_cyclic_local (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm (poincTrans' v)
  let vac : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hvac : V vac = vac := secondQuantization_vacuum _ _
  have hvac_symm : V.symm vac = vac := by
    apply V.injective
    rw [V.apply_symm_apply, hvac]
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a vac = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ wedgeVN m hm ∧ a vac = h} := by
    ext h
    rw [shiftedWedgeVN_eq_conj]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b vac, ⟨b, hb, rfl⟩, ?_⟩
      change V (b vac) = V (b (V.symm vac))
      rw [hvac_symm]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
      change V (b (V.symm vac)) = V (b vac)
      rw [hvac_symm]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous (wedge_vacuum_cyclic m hm)

private theorem pastNullShift_subalgebra (m : ℝ) (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) :
    shiftedWedgeVN m hm (pastNullRightShift b) ≤ wedgeVN m hm := by
  have h0 : wedgeVN m hm = shiftedWedgeVN m hm 0 := by
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  rw [h0]
  refine shiftedWedgeVN_le_of_subset m hm ?_
  change |-b - 0| ≤ b - 0
  rw [sub_zero, sub_zero, abs_neg, abs_of_nonneg hb]

def freeScalarTwoWedgeInclusions :
    TwoHalfSidedModularInclusions (ScalarFockSpace 1 one_pos) where
  M := wedgeVN 1 one_pos
  N_neg := wedgeNullShiftVN 1 one_pos 1
  N_pos := shiftedWedgeVN 1 one_pos (pastNullRightShift 1)
  sub_neg := unitNullWedgeInclusion.subalgebra
  sub_pos := pastNullShift_subalgebra 1 one_pos zero_le_one
  xi := vacuum (OneParticleSpace 1 one_pos)
  norm_xi := unitNullWedgeInclusion.norm_xi
  cyclic_neg := unitNullWedgeInclusion.cyclic_N
  cyclic_pos := shiftedWedgeVN_vacuum_cyclic_local 1 one_pos (pastNullRightShift 1)
  separating_M := unitNullWedgeInclusion.separating_M
  half_sided_neg := unitNullWedgeInclusion.half_sided_neg
  half_sided_pos := by
    intro t ht x hx
    let S_can : StandardModularData (ScalarFockSpace 1 one_pos) :=
      ({ M := wedgeVN 1 one_pos
         xi := vacuum (OneParticleSpace 1 one_pos)
         norm_xi := unitNullWedgeInclusion.norm_xi
         cyclic := (shiftedWedgeVN_vacuum_cyclic_local 1 one_pos (pastNullRightShift 1)).mono
           (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, pastNullShift_subalgebra 1 one_pos zero_le_one hb, rfl⟩)
         separating := unitNullWedgeInclusion.separating_M } :
        CyclicSeparatingData (ScalarFockSpace 1 one_pos)).toStandardModularData
    have hUeq : ∀ r : ℝ, S_can.D.unitary r = (wedgeStandardModularData 1 one_pos).D.unitary r :=
      standardModularData_unitary_eq S_can (wedgeStandardModularData 1 one_pos) rfl rfl
    have hsig : S_can.sigma t x = (wedgeStandardModularData 1 one_pos).sigma t x := by
      change S_can.D.unitary t * x * S_can.D.unitary (-t) =
        (wedgeStandardModularData 1 one_pos).D.unitary t * x *
          (wedgeStandardModularData 1 one_pos).D.unitary (-t)
      rw [hUeq t, hUeq (-t)]
    change S_can.sigma t x ∈ shiftedWedgeVN 1 one_pos (pastNullRightShift 1)
    rw [hsig]
    have hx' : x ∈ conjVonNeumannAlgebra
        (poincareFockEquiv 1 one_pos (poincTrans' (pastNullRightShift 1)))
        (wedgeVN 1 one_pos) := by
      rwa [shiftedWedgeVN_eq_conj] at hx
    rcases hx' with ⟨b, hb, rfl⟩
    let s : ℝ := -2 * Real.pi * t
    have hneg_s : -2 * Real.pi * (-t) = -s := by dsimp only [s]; ring
    have hbw_pos : (wedgeStandardModularData 1 one_pos).D.unitary t =
        poincare 1 one_pos (poincBoost' s) :=
      ContinuousLinearMap.ext (bisognano_wichmann_modular_flow 1 one_pos t)
    have hbw_neg : (wedgeStandardModularData 1 one_pos).D.unitary (-t) =
        poincare 1 one_pos (poincBoost' (-s)) := by
      ext ψ
      rw [bisognano_wichmann_modular_flow 1 one_pos (-t), hneg_s]
      rfl
    have hconj_eq : (wedgeStandardModularData 1 one_pos).sigma t
        ((poincareFockEquiv 1 one_pos (poincTrans' (pastNullRightShift 1))).conjStarAlgEquiv b) =
        (poincareFockEquiv 1 one_pos
          (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))).conjStarAlgEquiv
          ((wedgeStandardModularData 1 one_pos).sigma t b) := by
      ext ψ
      change (wedgeStandardModularData 1 one_pos).D.unitary t
          (poincare 1 one_pos (poincTrans' (pastNullRightShift 1))
            (b (poincare 1 one_pos (poincTrans' (pastNullRightShift 1))⁻¹
              ((wedgeStandardModularData 1 one_pos).D.unitary (-t) ψ)))) =
        poincare 1 one_pos (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))
          ((wedgeStandardModularData 1 one_pos).D.unitary t
            (b ((wedgeStandardModularData 1 one_pos).D.unitary (-t)
              (poincare 1 one_pos (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))⁻¹ ψ))))
      rw [hbw_pos, hbw_neg]
      have hL : poincare 1 one_pos (poincBoost' s)
            (poincare 1 one_pos (poincTrans' (pastNullRightShift 1))
              (b (poincare 1 one_pos (poincTrans' (pastNullRightShift 1))⁻¹
                (poincare 1 one_pos (poincBoost' (-s)) ψ)))) =
          poincare 1 one_pos (poincBoost' s * poincTrans' (pastNullRightShift 1))
            (b (poincare 1 one_pos
              ((poincTrans' (pastNullRightShift 1))⁻¹ * poincBoost' (-s)) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      have hR : poincare 1 one_pos (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))
            (poincare 1 one_pos (poincBoost' s)
              (b (poincare 1 one_pos (poincBoost' (-s))
                (poincare 1 one_pos
                  (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))⁻¹ ψ)))) =
          poincare 1 one_pos
            (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)) * poincBoost' s)
            (b (poincare 1 one_pos (poincBoost' (-s) *
              (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))⁻¹) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      rw [hL, hR, poincare_xBoost_conj_pastNullShift s 1]
      have hinv_b : (poincBoost' s)⁻¹ = poincBoost' (-s) := by
        apply inv_eq_of_mul_eq_one_right
        apply Prod.ext
        · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
          simp [lorentzAction]
        · change xBoost s * xBoost (-s) = 1
          rw [← xBoost_add, add_neg_cancel, xBoost_zero]
      have hinv_eq : (poincTrans' (pastNullRightShift 1))⁻¹ * poincBoost' (-s) =
          poincBoost' (-s) * (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))⁻¹ := by
        rw [← hinv_b, ← mul_inv_rev, ← mul_inv_rev, poincare_xBoost_conj_pastNullShift s 1]
      rw [hinv_eq]
    rw [hconj_eq]
    have hmem_exp :
        (poincareFockEquiv 1 one_pos
          (poincTrans' (pastNullRightShift (Real.exp (-s) * 1)))).conjStarAlgEquiv
          ((wedgeStandardModularData 1 one_pos).sigma t b) ∈
        shiftedWedgeVN 1 one_pos (pastNullRightShift (Real.exp (-s) * 1)) := by
      rw [shiftedWedgeVN_eq_conj]
      exact ⟨(wedgeStandardModularData 1 one_pos).sigma t b,
        (wedgeStandardModularData 1 one_pos).modular_covariance t b hb, rfl⟩
    have hns_nn : 0 ≤ -s := by
      dsimp only [s]
      nlinarith [Real.pi_pos]
    have hexp_ge : 1 ≤ Real.exp (-s) := Real.one_le_exp hns_nn
    have hle : shiftedWedgeVN 1 one_pos (pastNullRightShift (Real.exp (-s) * 1)) ≤
        shiftedWedgeVN 1 one_pos (pastNullRightShift 1) := by
      refine shiftedWedgeVN_le_of_subset 1 one_pos ?_
      change |-(Real.exp (-s) * 1) - (-1)| ≤ Real.exp (-s) * 1 - 1
      have hsub : -(Real.exp (-s) * 1) - (-1) = -(Real.exp (-s) - 1) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    exact hle hmem_exp

private theorem mobiusReal_dilationSL2R (s x : ℝ) :
    mobiusReal (dilationSL2R s) x = Real.exp s * x := by
  unfold mobiusReal dilationSL2R
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero, zero_mul, zero_add]
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.exp (s / 2) * x),
    ← mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

private theorem chiralMobiusFockEquiv_mul (M₁ M₂ : SL2R) (ψ : ChiralFockSpace) :
    chiralMobiusFockEquiv M₁ (chiralMobiusFockEquiv M₂ ψ) =
      chiralMobiusFockEquiv (M₁ * M₂) ψ := by
  unfold chiralMobiusFockEquiv
  rw [secondQuantizationEquiv_apply, secondQuantizationEquiv_apply,
    secondQuantizationEquiv_apply]
  have hcomp : (chiralMobiusOneParticle M₁).toLinearIsometry.comp
      (chiralMobiusOneParticle M₂).toLinearIsometry =
      (chiralMobiusOneParticle (M₁ * M₂)).toLinearIsometry := by
    refine LinearIsometry.ext fun u => ?_
    exact (chiralMobiusOneParticle_mul M₁ M₂ u).symm
  rw [← hcomp, secondQuantization_comp, ContinuousLinearMap.comp_apply]

private theorem chiralMobiusFockEquiv_one (ψ : ChiralFockSpace) :
    chiralMobiusFockEquiv (1 : SL2R) ψ = ψ := by
  unfold chiralMobiusFockEquiv
  rw [secondQuantizationEquiv_apply]
  have hone : (chiralMobiusOneParticle (1 : SL2R)).toLinearIsometry = LinearIsometry.id := by
    refine LinearIsometry.ext fun u => ?_
    exact chiralMobiusOneParticle_one u
  rw [hone, secondQuantization_id]
  rfl

private theorem chiral_halfLine_sigma_eq_dilation
    (S_can : StandardModularData ChiralFockSpace)
    (hM : S_can.M = chiralRegionVN (Ioi (0 : ℝ)))
    (hxi : S_can.xi = chiralVacuum)
    (t : ℝ) (a : ChiralFockSpace →L[ℂ] ChiralFockSpace) :
    S_can.sigma t a =
      (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).conjStarAlgEquiv a := by
  obtain ⟨S, hSM, hSxi, hSU, _⟩ := halfLine_bisognano_wichmann
  have hUeq := standardModularData_unitary_eq S_can S (hM.trans hSM.symm) (hxi.trans hSxi.symm)
  let V := chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))
  have hpos (ψ : ChiralFockSpace) : S_can.D.unitary t ψ = V ψ := by
    rw [hUeq t, hSU t]
  have hmul1 : dilationSL2R (-2 * Real.pi * t) * dilationSL2R (-2 * Real.pi * (-t)) = 1 := by
    apply Subtype.ext
    change (dilationSL2R (-2 * Real.pi * t)).val * (dilationSL2R (-2 * Real.pi * (-t))).val = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilationSL2R, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← Real.exp_add, show -(2 * Real.pi * t) / 2 + 2 * Real.pi * t / 2 = 0 by ring,
        Real.exp_zero]
    · rw [← Real.exp_add, show 2 * Real.pi * t / 2 + -(2 * Real.pi * t) / 2 = 0 by ring,
        Real.exp_zero]
  have hneg (ψ : ChiralFockSpace) : S_can.D.unitary (-t) ψ = V.symm ψ := by
    apply V.injective
    rw [V.apply_symm_apply, hUeq (-t), hSU (-t)]
    exact (chiralMobiusFockEquiv_mul _ _ ψ).trans (by rw [hmul1, chiralMobiusFockEquiv_one])
  ext ψ
  change S_can.D.unitary t (a (S_can.D.unitary (-t) ψ)) = V (a (V.symm ψ))
  rw [hpos, hneg]

private theorem chiral_Ioo_disjoint_Iio : Disjoint (Ioo (0 : ℝ) 1) (Iio (0 : ℝ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Ioo.mp h1).1 (Set.mem_Iio.mp h2)

def chiralTwoHsmInclusions :
    TwoHalfSidedModularInclusions ChiralFockSpace where
  M := chiralRegionVN (Ioi (0 : ℝ))
  N_neg := chiralRegionVN (Ioi (1 : ℝ))
  N_pos := chiralRegionVN (Ioo (0 : ℝ) 1)
  sub_neg := chiralRegionVN_isotony (Set.Ioi_subset_Ioi zero_le_one)
  sub_pos := chiralRegionVN_isotony (fun _ hx => hx.1)
  xi := chiralVacuum
  norm_xi := vacuum_norm ChiralOneParticleSpace
  cyclic_neg := (shiftedHalfLineCutRelativeData 1 0).cyclic_phi
  cyclic_pos :=
    (chiralRegionVacuumRelativeData (Ioo (0 : ℝ) 1) isOpen_Ioo ⟨(1 : ℝ) / 2, by norm_num⟩
      ⟨Iio (0 : ℝ), isOpen_Iio, ⟨-1, by norm_num⟩, chiral_Ioo_disjoint_Iio⟩ 0).cyclic_phi
  separating_M := (halfLineCutRelativeData 0).separating_phi
  half_sided_neg := by
    intro t ht a ha
    let S_can := ({
      M := chiralRegionVN (Ioi (0 : ℝ))
      xi := chiralVacuum
      norm_xi := vacuum_norm ChiralOneParticleSpace
      cyclic := (shiftedHalfLineCutRelativeData 1 0).cyclic_phi.mono
        (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, chiralRegionVN_isotony (Set.Ioi_subset_Ioi zero_le_one) hb, rfl⟩)
      separating := (halfLineCutRelativeData 0).separating_phi } :
      CyclicSeparatingData ChiralFockSpace).toStandardModularData
    change S_can.sigma t a ∈ chiralRegionVN (Ioi (1 : ℝ))
    rw [chiral_halfLine_sigma_eq_dilation S_can rfl rfl t a]
    have hpole : ∀ y ∈ Ioi (1 : ℝ),
        (dilationSL2R (-2 * Real.pi * t)).val 1 0 * y +
          (dilationSL2R (-2 * Real.pi * t)).val 1 1 ≠ 0 := by
      intro y _
      change 0 * y + Real.exp (-(-2 * Real.pi * t) / 2) ≠ 0
      rw [zero_mul, zero_add]
      exact (Real.exp_pos _).ne'
    have hmem : (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).conjStarAlgEquiv a ∈
        chiralRegionVN (mobiusReal (dilationSL2R (-2 * Real.pi * t)) '' Ioi (1 : ℝ)) := by
      rw [← chiralRegionVN_mobius_covariance (dilationSL2R (-2 * Real.pi * t)) (Ioi 1) hpole]
      exact ⟨a, ha, rfl⟩
    have hsub : mobiusReal (dilationSL2R (-2 * Real.pi * t)) '' Ioi (1 : ℝ) ⊆ Ioi (1 : ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mobiusReal_dilationSL2R]
      have hy1 : (1 : ℝ) < y := hy
      have hexp : 1 ≤ Real.exp (-2 * Real.pi * t) :=
        Real.one_le_exp (by nlinarith [Real.pi_pos])
      change (1 : ℝ) < Real.exp (-2 * Real.pi * t) * y
      nlinarith
    exact chiralRegionVN_isotony hsub hmem
  half_sided_pos := by
    intro t ht a ha
    let S_can := ({
      M := chiralRegionVN (Ioi (0 : ℝ))
      xi := chiralVacuum
      norm_xi := vacuum_norm ChiralOneParticleSpace
      cyclic :=
        ((chiralRegionVacuumRelativeData (Ioo (0 : ℝ) 1) isOpen_Ioo ⟨(1 : ℝ) / 2, by norm_num⟩
          ⟨Iio (0 : ℝ), isOpen_Iio, ⟨-1, by norm_num⟩, chiral_Ioo_disjoint_Iio⟩ 0).cyclic_phi).mono
          (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, chiralRegionVN_isotony Set.Ioo_subset_Ioi_self hb, rfl⟩)
      separating := (halfLineCutRelativeData 0).separating_phi } :
      CyclicSeparatingData ChiralFockSpace).toStandardModularData
    change S_can.sigma t a ∈ chiralRegionVN (Ioo (0 : ℝ) 1)
    rw [chiral_halfLine_sigma_eq_dilation S_can rfl rfl t a]
    have hpole : ∀ y ∈ Ioo (0 : ℝ) 1,
        (dilationSL2R (-2 * Real.pi * t)).val 1 0 * y +
          (dilationSL2R (-2 * Real.pi * t)).val 1 1 ≠ 0 := by
      intro y _
      change 0 * y + Real.exp (-(-2 * Real.pi * t) / 2) ≠ 0
      rw [zero_mul, zero_add]
      exact (Real.exp_pos _).ne'
    have hmem : (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).conjStarAlgEquiv a ∈
        chiralRegionVN (mobiusReal (dilationSL2R (-2 * Real.pi * t)) '' Ioo (0 : ℝ) 1) := by
      rw [← chiralRegionVN_mobius_covariance (dilationSL2R (-2 * Real.pi * t)) (Ioo 0 1) hpole]
      exact ⟨a, ha, rfl⟩
    have hsub : mobiusReal (dilationSL2R (-2 * Real.pi * t)) '' Ioo (0 : ℝ) 1 ⊆
        Ioo (0 : ℝ) 1 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mobiusReal_dilationSL2R]
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      have hexp_le : Real.exp (-2 * Real.pi * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      exact ⟨mul_pos hexp_pos hy.1, by nlinarith [hy.1, hy.2]⟩
    exact chiralRegionVN_isotony hsub hmem

end ConcreteModels

section MainHeadlines

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem two_halfSided_modular_inclusions_poincare2D
    (P : TwoHalfSidedModularInclusions H)
    (hcomm : BorchersShiftsCommute P) :
    ∃! R : Poincare2DRep H,
      ∃ U_neg U_pos : StronglyContUnitaryGroup H,
        IsModularPoincare2DRep P U_neg U_pos R := by
  sorry

theorem poincare2D_hsm_witness_and_noncommuting_control :
    (freeScalarTwoWedgeInclusions.N_neg ≠ freeScalarTwoWedgeInclusions.M ∧
      freeScalarTwoWedgeInclusions.N_pos ≠ freeScalarTwoWedgeInclusions.M ∧
      freeScalarTwoWedgeInclusions.N_neg ≠ freeScalarTwoWedgeInclusions.N_pos ∧
      BorchersShiftsCommute freeScalarTwoWedgeInclusions ∧
      ∃ (R : Poincare2DRep (ScalarFockSpace 1 one_pos))
        (U_neg U_pos : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos)),
        IsModularPoincare2DRep freeScalarTwoWedgeInclusions U_neg U_pos R ∧
        (∀ g : Poincare2D,
          (R.rep g).toClm = poincare 1 one_pos (![g.t, g.x, 0, 0], xBoost g.rapidity)) ∧
        (R.rep ⟨1, 0, 0⟩).toClm ≠ 1 ∧
        (R.rep ⟨0, 1, 0⟩).toClm ≠ 1 ∧
        (R.rep ⟨0, 0, 1⟩).toClm ≠ 1) ∧
    (chiralTwoHsmInclusions.N_neg ≠ chiralTwoHsmInclusions.M ∧
      chiralTwoHsmInclusions.N_pos ≠ chiralTwoHsmInclusions.M ∧
      chiralTwoHsmInclusions.N_neg ≠ chiralTwoHsmInclusions.N_pos ∧
      ¬ BorchersShiftsCommute chiralTwoHsmInclusions ∧
      (∃ U_neg U_pos : StronglyContUnitaryGroup ChiralFockSpace,
        IsBorchersTranslation chiralTwoHsmInclusions.toNegInclusion U_neg ∧
        IsPosBorchersTranslation chiralTwoHsmInclusions.toPosInclusion U_pos ∧
        (U_neg.U 1).toClm * (U_pos.U (-1)).toClm ≠
          (U_pos.U (-1)).toClm * (U_neg.U 1).toClm) ∧
      ¬ ∃ (R : Poincare2DRep ChiralFockSpace)
        (U_neg U_pos : StronglyContUnitaryGroup ChiralFockSpace),
        IsModularPoincare2DRep chiralTwoHsmInclusions U_neg U_pos R) := by
  sorry

end MainHeadlines

assert_pure_kernel boost2D
assert_pure_kernel Poincare2D
assert_pure_kernel Poincare2DRep
assert_pure_kernel Poincare2DRep.translationRay
assert_pure_kernel Poincare2DRep.timeGroup
assert_pure_kernel Poincare2DRep.spaceGroup
assert_pure_kernel Poincare2DRep.boostGroup
assert_pure_kernel forwardLightCone2D
assert_pure_kernel BorelPVM2
assert_pure_kernel BorelPVM2.marginalEnergy
assert_pure_kernel BorelPVM2.marginalMomentum
assert_pure_kernel SatisfiesSpectrumCondition2D
assert_pure_kernel PosHalfSidedModularInclusion
assert_pure_kernel PosHalfSidedModularInclusion.dataM
assert_pure_kernel PosHalfSidedModularInclusion.dataN
assert_pure_kernel PosHalfSidedModularInclusion.modM
assert_pure_kernel PosHalfSidedModularInclusion.modN
assert_pure_kernel PosHalfSidedModularInclusion.IsProper
assert_pure_kernel IsPosBorchersTranslation
assert_pure_kernel TwoHalfSidedModularInclusions
assert_pure_kernel TwoHalfSidedModularInclusions.toNegInclusion
assert_pure_kernel TwoHalfSidedModularInclusions.toPosInclusion
assert_pure_kernel TwoHalfSidedModularInclusions.modM
assert_pure_kernel BorchersShiftsCommute
assert_pure_kernel IsModularPoincare2DRep
assert_pure_kernel pastNullRightShift
assert_pure_kernel freeScalarTwoWedgeInclusions
assert_pure_kernel chiralTwoHsmInclusions

end

end PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D
