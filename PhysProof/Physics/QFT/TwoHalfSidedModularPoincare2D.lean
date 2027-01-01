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

@[reducible] def poincare2DGroup : Group Poincare2D where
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

attribute [local instance] poincare2DGroup

@[reducible] def poincare2DTopology : TopologicalSpace Poincare2D :=
  TopologicalSpace.induced (fun g : Poincare2D => (g.t, g.x, g.rapidity)) inferInstance

attribute [local instance] poincare2DTopology

private theorem continuous_poincare2D_mk {X : Type*} [TopologicalSpace X]
    {f₁ f₂ f₃ : X → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun y => (⟨f₁ y, f₂ y, f₃ y⟩ : Poincare2D)) :=
  continuous_induced_rng.mpr (h₁.prodMk (h₂.prodMk h₃))

end Poincare2DGroup

attribute [local instance] poincare2DGroup poincare2DTopology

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

private theorem jConj_one (S : StandardModularData H) : S.jConjugate 1 = 1 := by
  ext x
  rw [S.jConjugate_apply]
  exact S.conjugation x

private theorem jConj_zero (S : StandardModularData H) : S.jConjugate 0 = 0 := by
  ext x
  rw [S.jConjugate_apply]
  exact map_zero S.J

private theorem jConj_add (S : StandardModularData H) (a b : H →L[ℂ] H) :
    S.jConjugate (a + b) = S.jConjugate a + S.jConjugate b := by
  ext x
  rw [S.jConjugate_apply]
  exact map_add S.J (a (S.J x)) (b (S.J x))

private theorem jConj_mul (S : StandardModularData H) (a b : H →L[ℂ] H) :
    S.jConjugate (a * b) = S.jConjugate a * S.jConjugate b := by
  ext x
  change S.J (a (b (S.J x))) = S.J (a (S.J (S.J (b (S.J x)))))
  rw [S.conjugation]

private theorem jConj_smul (S : StandardModularData H) (c : ℂ) (a : H →L[ℂ] H) :
    S.jConjugate (c • a) = starRingEnd ℂ c • S.jConjugate a := by
  ext x
  change S.J (c • a (S.J x)) = starRingEnd ℂ c • S.J (a (S.J x))
  exact map_smulₛₗ S.J c (a (S.J x))

private theorem jConj_star (S : StandardModularData H) (a : H →L[ℂ] H) :
    S.jConjugate (star a) = star (S.jConjugate a) := by
  rw [ContinuousLinearMap.star_eq_adjoint (S.jConjugate a)]
  refine (ContinuousLinearMap.eq_adjoint_iff (S.jConjugate (star a))
    (S.jConjugate a)).mpr fun x y => ?_
  have hinner (u v : H) : inner ℂ (S.J u) (S.J v) = inner ℂ v u := by
    rw [antiunitary_inner S.J u v, Complex.star_def, inner_conj_symm]
  have h1 : inner ℂ (S.jConjugate (star a) x) y = inner ℂ (S.J y) ((star a) (S.J x)) := by
    rw [S.jConjugate_apply]
    conv_lhs => rw [← S.conjugation y]
    exact hinner _ _
  have h2 : inner ℂ x (S.jConjugate a y) = inner ℂ (a (S.J y)) (S.J x) := by
    rw [S.jConjugate_apply]
    conv_lhs => rw [← S.conjugation x]
    exact hinner _ _
  rw [h1, h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem jConj_centralizer (S : StandardModularData H) (T : Set (H →L[ℂ] H)) :
    S.jConjugate '' Set.centralizer T = Set.centralizer (S.jConjugate '' T) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩ c' hc'
    rcases hc' with ⟨c, hc, rfl⟩
    rw [← jConj_mul, ← jConj_mul, hb c hc]
  · intro ha
    refine ⟨S.jConjugate a, ?_, S.jConjugate_involutive a⟩
    intro b hb
    have h1 := congrArg S.jConjugate (ha (S.jConjugate b) ⟨b, hb, rfl⟩)
    rw [jConj_mul, jConj_mul, S.jConjugate_involutive] at h1
    exact h1

private theorem exists_jConjVN (S₀ : StandardModularData H) (M : VonNeumannAlgebra H) :
    ∃ M' : VonNeumannAlgebra H, ∀ a : H →L[ℂ] H, a ∈ M' ↔ S₀.jConjugate a ∈ M := by
  let M' : VonNeumannAlgebra H :=
    { carrier := {T : H →L[ℂ] H | S₀.jConjugate T ∈ M}
      mul_mem' := fun {a b} ha hb => by
        change S₀.jConjugate (a * b) ∈ M
        rw [jConj_mul]
        exact mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        change S₀.jConjugate (a + b) ∈ M
        rw [jConj_add]
        exact add_mem ha hb
      algebraMap_mem' := fun c => by
        change S₀.jConjugate (algebraMap ℂ (H →L[ℂ] H) c) ∈ M
        rw [Algebra.algebraMap_eq_smul_one, jConj_smul, jConj_one,
          ← Algebra.algebraMap_eq_smul_one]
        exact algebraMap_mem M _
      star_mem' := fun {a} ha => by
        change S₀.jConjugate (star a) ∈ M
        rw [jConj_star]
        exact star_mem ha
      centralizer_centralizer' := by
        have hcar : ({T : H →L[ℂ] H | S₀.jConjugate T ∈ M} : Set (H →L[ℂ] H)) =
            S₀.jConjugate '' (M : Set (H →L[ℂ] H)) := by
          ext T
          constructor
          · intro hT; exact ⟨S₀.jConjugate T, hT, S₀.jConjugate_involutive T⟩
          · rintro ⟨a, ha, rfl⟩
            change S₀.jConjugate (S₀.jConjugate a) ∈ M
            rwa [S₀.jConjugate_involutive]
        change Set.centralizer (Set.centralizer {T : H →L[ℂ] H | S₀.jConjugate T ∈ M}) = _
        rw [hcar, ← jConj_centralizer, ← jConj_centralizer, M.centralizer_centralizer] }
  exact ⟨M', fun _ => Iff.rfl⟩

private theorem exists_jConjRealSpectralCalculus (S₀ : StandardModularData H)
    (D : RealSpectralCalculus H) :
    ∃ D' : RealSpectralCalculus H,
      (∀ t : ℝ, D'.unitary t = S₀.jConjugate (D.unitary (-t))) ∧
      (∀ u q : H, (u, q) ∈ D'.halfGraph ↔ (S₀.J u, S₀.J q) ∈ D.halfGraph) := by
  let D' : RealSpectralCalculus H :=
    { calculus :=
        { toFun := fun f => S₀.jConjugate (D.calculus (star f))
          map_one' := by rw [star_one, map_one, jConj_one]
          map_mul' := fun f g => by rw [star_mul, mul_comm (star g), map_mul, jConj_mul]
          map_zero' := by rw [star_zero, map_zero, jConj_zero]
          map_add' := fun f g => by rw [star_add, map_add, jConj_add]
          commutes' := fun c => by
            have hst : star (algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) c) =
                algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) (starRingEnd ℂ c) := by
              ext u; rfl
            rw [hst, AlgHomClass.commutes D.calculus, Algebra.algebraMap_eq_smul_one,
              jConj_smul, jConj_one, starRingEnd_self_apply, ← Algebra.algebraMap_eq_smul_one]
          map_star' := fun f => by rw [star_star, ← jConj_star, ← map_star, star_star] }
      nondegenerate := by
        have hKdense : Dense (S₀.J '' {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
            HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, D.calculus f k = h}) :=
          S₀.J.surjective.denseRange.dense_image S₀.J.continuous D.nondegenerate
        refine hKdense.mono ?_
        rintro _ ⟨_, ⟨f, hf, k, rfl⟩, rfl⟩
        refine ⟨star f, hf.comp_left (star_zero ℂ), S₀.J k, ?_⟩
        change S₀.J (D.calculus (star (star f)) (S₀.J (S₀.J k))) = S₀.J (D.calculus f k)
        rw [star_star, S₀.conjugation] }
  refine ⟨D', ?_, ?_⟩
  · intro t
    change S₀.jConjugate (D.calculus (star (spectralCharacter t))) = _
    rw [spectralCharacter_star]
    rfl
  · intro u q
    have hst (n : ℕ) : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext x
      change star ((Real.exp (min (n : ℝ) x / 2) : ℝ) : ℂ) =
        ((Real.exp (min (n : ℝ) x / 2) : ℝ) : ℂ)
      simp only [Complex.star_def, Complex.conj_ofReal]
    constructor
    · intro h
      have hc := S₀.J.continuous.continuousAt.tendsto.comp h
      refine hc.congr fun n => ?_
      change S₀.J (S₀.J (D.calculus (star (halfExponentialCutoff n)) (S₀.J u))) =
        D.calculus (halfExponentialCutoff n) (S₀.J u)
      rw [S₀.conjugation, hst]
    · intro h
      have hc := S₀.J.continuous.continuousAt.tendsto.comp h
      rw [S₀.conjugation q] at hc
      refine hc.congr fun n => ?_
      change S₀.J (D.calculus (halfExponentialCutoff n) (S₀.J u)) =
        S₀.J (D.calculus (star (halfExponentialCutoff n)) (S₀.J u))
      rw [hst]

private theorem exists_jConjStandardModularData (S₀ S : StandardModularData H) :
    ∃ S' : StandardModularData H,
      (∀ a : H →L[ℂ] H, a ∈ S'.M ↔ S₀.jConjugate a ∈ S.M) ∧
      S'.xi = S₀.J S.xi ∧
      (∀ t : ℝ, S'.D.unitary t = S₀.jConjugate (S.D.unitary (-t))) ∧
      (∀ x : H, S'.J x = S₀.J (S.J (S₀.J x))) := by
  obtain ⟨M', hM'⟩ := exists_jConjVN S₀ S.M
  obtain ⟨D', hD'_u, hD'_hg⟩ := exists_jConjRealSpectralCalculus S₀ S.D
  let J' : H ≃ₗᵢ⋆[ℂ] H :=
    { toFun := fun x => S₀.J (S.J (S₀.J x))
      invFun := fun x => S₀.J (S.J (S₀.J x))
      left_inv := fun x => by
        change S₀.J (S.J (S₀.J (S₀.J (S.J (S₀.J x))))) = x
        rw [S₀.conjugation, S.conjugation, S₀.conjugation]
      right_inv := fun x => by
        change S₀.J (S.J (S₀.J (S₀.J (S.J (S₀.J x))))) = x
        rw [S₀.conjugation, S.conjugation, S₀.conjugation]
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by simp only [map_smulₛₗ, starRingEnd_self_apply]
      norm_map' := fun x => by
        change ‖S₀.J (S.J (S₀.J x))‖ = ‖x‖
        rw [S₀.J.norm_map, S.J.norm_map, S₀.J.norm_map] }
  let S' : StandardModularData H :=
    { M := M'
      xi := S₀.J S.xi
      norm_xi := by rw [S₀.J.norm_map, S.norm_xi]
      cyclic := by
        have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ M' ∧ a (S₀.J S.xi) = h} =
            S₀.J '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ b S.xi = h} := by
          ext h
          constructor
          · rintro ⟨a, ha, rfl⟩
            refine ⟨(S₀.jConjugate a) S.xi, ⟨S₀.jConjugate a, (hM' a).mp ha, rfl⟩, ?_⟩
            rw [S₀.jConjugate_apply, S₀.conjugation]
          · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
            refine ⟨S₀.jConjugate b, (hM' _).mpr (by rwa [S₀.jConjugate_involutive]), ?_⟩
            rw [S₀.jConjugate_apply, S₀.conjugation]
        rw [hset]
        exact S₀.J.surjective.denseRange.dense_image S₀.J.continuous S.cyclic
      separating := fun a ha h0 => by
        have hb0 : (S₀.jConjugate a) S.xi = 0 := by
          rw [S₀.jConjugate_apply, h0, map_zero]
        have h1 := S.separating (S₀.jConjugate a) ((hM' a).mp ha) hb0
        have h2 := congrArg S₀.jConjugate h1
        rw [S₀.jConjugate_involutive, jConj_zero] at h2
        exact h2
      D := D'
      J := J'
      conjugation := fun x => by
        change S₀.J (S.J (S₀.J (S₀.J (S.J (S₀.J x))))) = x
        rw [S₀.conjugation, S.conjugation, S₀.conjugation]
      tomita_graph := by
        let Φ : H × H ≃ₜ H × H := S₀.J.toHomeomorph.prodCongr S₀.J.toHomeomorph
        have hcore : {p : H × H | ∃ a : H →L[ℂ] H, a ∈ M' ∧
              p = (a (S₀.J S.xi), (star a) (S₀.J S.xi))} =
            Φ '' {p : H × H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ p = (b S.xi, (star b) S.xi)} := by
          ext ⟨u, v⟩
          constructor
          · rintro ⟨a, ha, hp⟩
            refine ⟨((S₀.jConjugate a) S.xi, (star (S₀.jConjugate a)) S.xi),
              ⟨S₀.jConjugate a, (hM' a).mp ha, rfl⟩, ?_⟩
            rw [hp]
            apply Prod.ext
            · change S₀.J ((S₀.jConjugate a) S.xi) = a (S₀.J S.xi)
              rw [S₀.jConjugate_apply, S₀.conjugation]
            · change S₀.J ((star (S₀.jConjugate a)) S.xi) = (star a) (S₀.J S.xi)
              rw [← jConj_star, S₀.jConjugate_apply, S₀.conjugation]
          · rintro ⟨_, ⟨b, hb, rfl⟩, hp⟩
            refine ⟨S₀.jConjugate b, (hM' _).mpr (by rwa [S₀.jConjugate_involutive]), ?_⟩
            rw [← hp]
            apply Prod.ext
            · change S₀.J (b S.xi) = (S₀.jConjugate b) (S₀.J S.xi)
              rw [S₀.jConjugate_apply, S₀.conjugation]
            · change S₀.J ((star b) S.xi) = (star (S₀.jConjugate b)) (S₀.J S.xi)
              rw [← jConj_star, S₀.jConjugate_apply, S₀.conjugation]
        rw [hcore, ← Φ.image_closure, S.tomita_graph]
        ext ⟨u, v⟩
        constructor
        · rintro ⟨⟨x, y⟩, ⟨q, hq, hy⟩, hxy⟩
          have hu : S₀.J x = u := congrArg Prod.fst hxy
          have hv : S₀.J y = v := congrArg Prod.snd hxy
          have hy' : y = S.J q := hy
          refine ⟨S₀.J q, ?_, ?_⟩
          · rw [hD'_hg, ← hu, S₀.conjugation x, S₀.conjugation q]
            exact hq
          · rw [← hv, hy']
            change S₀.J (S.J q) = S₀.J (S.J (S₀.J (S₀.J q)))
            rw [S₀.conjugation q]
        · rintro ⟨q, hq, hv⟩
          rw [hD'_hg] at hq
          refine ⟨(S₀.J u, S₀.J v), ⟨S₀.J q, hq, ?_⟩,
            Prod.ext (S₀.conjugation u) (S₀.conjugation v)⟩
          change S₀.J v = S.J (S₀.J q)
          have hv' : v = S₀.J (S.J (S₀.J q)) := hv
          rw [hv', S₀.conjugation] }
  exact ⟨S', hM', rfl, hD'_u, fun _ => rfl⟩

private theorem standardModularData_J_unitary_comm (S : StandardModularData H) (t : ℝ) :
    S.jConjugate (S.D.unitary t) = S.D.unitary t := by
  obtain ⟨S₂, hM₂, hxi₂, hD₂, _⟩ := exists_jConjStandardModularData S S
  have hM : S.commutantData.M = S₂.M := by
    ext a
    rw [hM₂ a]
    exact ⟨S.jConjugate_mem a, fun ha => by
      have h := S.jConjugate_mem_commutant _ ha
      rwa [S.jConjugate_involutive] at h⟩
  have hxi : S.commutantData.xi = S₂.xi := by
    rw [hxi₂]
    exact S.J_fixes_xi.symm
  have hU := standardModularData_unitary_eq S.commutantData S₂ hM hxi (-t)
  have h1 : S.commutantData.D.unitary (-t) = S.D.unitary t := by
    change S.D.reverse.unitary (-t) = S.D.unitary t
    rw [S.D.reverse_unitary, neg_neg]
  have h2 : S₂.D.unitary (-t) = S.jConjugate (S.D.unitary t) := by
    rw [hD₂ (-t), neg_neg]
  rw [h1, h2] at hU
  exact hU.symm

private theorem standardModularData_J_unitary_apply (S : StandardModularData H) (t : ℝ) (x : H) :
    S.J (S.D.unitary t x) = S.D.unitary t (S.J x) := by
  have h := congrArg (fun T : H →L[ℂ] H => T (S.J x)) (standardModularData_J_unitary_comm S t)
  rw [S.jConjugate_apply, S.conjugation] at h
  exact h

private theorem standardModularData_sigma_eq (S₁ S₂ : StandardModularData H)
    (hM : S₁.M = S₂.M) (hxi : S₁.xi = S₂.xi) (t : ℝ) (a : H →L[ℂ] H) :
    S₁.sigma t a = S₂.sigma t a := by
  change S₁.D.unitary t * a * S₁.D.unitary (-t) = S₂.D.unitary t * a * S₂.D.unitary (-t)
  rw [standardModularData_unitary_eq S₁ S₂ hM hxi t,
    standardModularData_unitary_eq S₁ S₂ hM hxi (-t)]

private theorem exists_posToNegInclusion (I : PosHalfSidedModularInclusion H) :
    ∃ J : HalfSidedModularInclusion H,
      J.M = I.M.commutant ∧
      (∀ a : H →L[ℂ] H, a ∈ J.N ↔ I.modM.jConjugate a ∈ I.N) ∧
      (∀ t : ℝ, J.modM.D.unitary t = I.modM.D.unitary (-t)) ∧
      (∀ x : H, J.modM.J x = I.modM.J x) ∧
      (∀ t : ℝ, J.modN.D.unitary t = I.modM.jConjugate (I.modN.D.unitary (-t))) ∧
      (∀ x : H, J.modN.J x = I.modM.J (I.modN.J (I.modM.J x))) ∧
      J.xi = I.xi := by
  obtain ⟨S_N, hSN_M, hSN_xi, hSN_D, hSN_J⟩ := exists_jConjStandardModularData I.modM I.modN
  have hxiN : S_N.xi = I.xi := hSN_xi.trans I.modM.J_fixes_xi
  let J : HalfSidedModularInclusion H :=
    { M := I.M.commutant
      N := S_N.M
      subalgebra := fun a ha => by
        have hM : I.modM.jConjugate a ∈ I.M := I.subalgebra ((hSN_M a).mp ha)
        have h := I.modM.jConjugate_mem_commutant _ hM
        rwa [I.modM.jConjugate_involutive] at h
      xi := I.xi
      norm_xi := I.norm_xi
      cyclic_N := by
        have hcyc := S_N.cyclic
        rwa [hxiN] at hcyc
      separating_M := I.modM.commutant_separating
      half_sided_neg := by
        intro t ht a ha
        suffices hgoal : I.modM.commutantData.sigma t a ∈ S_N.M by
          rw [standardModularData_sigma_eq _ I.modM.commutantData]
          · exact hgoal
          · rfl
          · rfl
        rw [hSN_M]
        change I.modM.jConjugate
          (I.modM.D.reverse.unitary t * a * I.modM.D.reverse.unitary (-t)) ∈ I.N
        rw [I.modM.D.reverse_unitary t, I.modM.D.reverse_unitary (-t), neg_neg,
          jConj_mul, jConj_mul,
          standardModularData_J_unitary_comm I.modM (-t),
          standardModularData_J_unitary_comm I.modM t]
        have h0 : 0 ≤ -t := by linarith
        have haN : I.modM.jConjugate a ∈ I.N := (hSN_M a).mp ha
        have hmem' : I.modM.sigma (-t) (I.modM.jConjugate a) ∈ I.N := by
          have h := I.half_sided_pos (-t) h0 (I.modM.jConjugate a) haN
          rw [standardModularData_sigma_eq _ I.modM] at h
          · exact h
          · rfl
          · rfl
        change I.modM.D.unitary (-t) * I.modM.jConjugate a * I.modM.D.unitary (-(-t)) ∈ I.N
          at hmem'
        rwa [neg_neg] at hmem' }
  refine ⟨J, rfl, hSN_M, ?_, ?_, ?_, ?_, rfl⟩
  · intro t
    exact (standardModularData_unitary_eq J.modM I.modM.commutantData rfl rfl t).trans
      (I.modM.D.reverse_unitary t)
  · intro x
    exact standardModularData_J_eq J.modM I.modM.commutantData rfl rfl x
  · intro t
    exact (standardModularData_unitary_eq J.modN S_N rfl hxiN.symm t).trans (hSN_D t)
  · intro x
    exact (standardModularData_J_eq J.modN S_N rfl hxiN.symm x).trans (hSN_J x)

private theorem isBorchersTranslation_posToNeg_of_isPos
    (I : PosHalfSidedModularInclusion H) (J : HalfSidedModularInclusion H)
    (hJM_M : J.M = I.M.commutant)
    (hJN_N : ∀ a : H →L[ℂ] H, a ∈ J.N ↔ I.modM.jConjugate a ∈ I.N)
    (hJ_modM_U : ∀ t : ℝ, J.modM.D.unitary t = I.modM.D.unitary (-t))
    (hJ_modM_J : ∀ x : H, J.modM.J x = I.modM.J x)
    (hJ_modN_U : ∀ t : ℝ, J.modN.D.unitary t = I.modM.jConjugate (I.modN.D.unitary (-t)))
    (hJ_modN_J : ∀ x : H, J.modN.J x = I.modM.J (I.modN.J (I.modM.J x)))
    (hJ_xi : J.xi = I.xi)
    (U : StronglyContUnitaryGroup H) (hU : IsPosBorchersTranslation I U) :
    IsBorchersTranslation J U := by
  rcases hU with ⟨hpos, hfix, hdilM, hdilN, hJM, hJN, hcoc, hN_eq, hU2, hN_iff, hcomp⟩
  have hJU (s : ℝ) : I.modM.jConjugate (U.U s).toClm = (U.U (-s)).toClm :=
    ContinuousLinearMap.ext (hJM s)
  refine ⟨hpos, fun s => by rw [hJ_xi]; exact hfix s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    rw [hJ_modM_U t, hJ_modM_U (-t), neg_neg]
    have h := hdilM (-t) s
    rw [neg_neg, show 2 * Real.pi * (-t) = -2 * Real.pi * t by ring] at h
    exact h
  · intro t s
    rw [hJ_modN_U t, hJ_modN_U (-t), neg_neg]
    have h1 := congrArg I.modM.jConjugate (hdilN (-t) (-s))
    rw [jConj_mul, jConj_mul, hJU (-s), hJU, neg_neg, neg_neg] at h1
    have harg : -(Real.exp (2 * Real.pi * -t) * -s) = Real.exp (-2 * Real.pi * t) * s := by
      rw [show 2 * Real.pi * -t = -2 * Real.pi * t by ring]; ring
    rwa [harg] at h1
  · intro s x
    rw [hJ_modM_J, hJ_modM_J]
    exact hJM s x
  · intro s x
    rw [hJ_modN_J, hJ_modN_J]
    rw [hJM s (I.modN.J (I.modM.J x)), hJN (-s) (I.modM.J x), neg_neg, hJM s x]
  · intro t
    rw [hJ_modN_U (-t), neg_neg, hJ_modM_U t]
    have h1 := congrArg I.modM.jConjugate (hcoc t)
    rw [hJU, jConj_mul, standardModularData_J_unitary_comm I.modM (-t)] at h1
    simpa only [neg_sub] using h1
  · intro t
    rw [hJ_modN_U t, hJ_modM_U t]
    have h1 := congrArg I.modM.jConjugate (hN_eq (-t))
    rw [jConj_mul, jConj_mul, hJU (-1), hJU 1, neg_neg,
      standardModularData_J_unitary_comm I.modM (-t)] at h1
    exact h1
  · intro x
    rw [hJ_modN_J, hJ_modM_J]
    have h1 := congrArg I.modM.J (hU2 (I.modM.J x))
    rw [hJM (-2) x, neg_neg] at h1
    exact h1
  · intro a
    rw [hJN_N a, hJM_M, hN_iff (I.modM.jConjugate a)]
    have h1 : (U.U 1).toClm * I.modM.jConjugate a * (U.U (-1)).toClm =
        I.modM.jConjugate ((U.U (-1)).toClm * a * (U.U 1).toClm) := by
      rw [jConj_mul, jConj_mul, hJU (-1), hJU 1, neg_neg]
    rw [h1]
    constructor
    · intro hm
      have h := I.modM.jConjugate_mem_commutant _ hm
      rwa [I.modM.jConjugate_involutive] at h
    · exact I.modM.jConjugate_mem _
  · intro s hs a ha
    rw [hJM_M] at ha ⊢
    have haM : I.modM.jConjugate a ∈ I.M := I.modM.jConjugate_mem a ha
    have h1 := hcomp s hs (I.modM.jConjugate a) haM
    have h2 := I.modM.jConjugate_mem_commutant _ h1
    have h3 : I.modM.jConjugate
        ((U.U (-s)).toClm * I.modM.jConjugate a * (U.U s).toClm) =
        (U.U s).toClm * a * (U.U (-s)).toClm := by
      rw [jConj_mul, jConj_mul, hJU (-s), hJU s, neg_neg, I.modM.jConjugate_involutive]
    rwa [h3] at h2

private theorem isPosBorchersTranslation_of_isBorchersTranslation_posToNeg
    (I : PosHalfSidedModularInclusion H) (J : HalfSidedModularInclusion H)
    (hJM_M : J.M = I.M.commutant)
    (hJN_N : ∀ a : H →L[ℂ] H, a ∈ J.N ↔ I.modM.jConjugate a ∈ I.N)
    (hJ_modM_U : ∀ t : ℝ, J.modM.D.unitary t = I.modM.D.unitary (-t))
    (hJ_modM_J : ∀ x : H, J.modM.J x = I.modM.J x)
    (hJ_modN_U : ∀ t : ℝ, J.modN.D.unitary t = I.modM.jConjugate (I.modN.D.unitary (-t)))
    (hJ_modN_J : ∀ x : H, J.modN.J x = I.modM.J (I.modN.J (I.modM.J x)))
    (hJ_xi : J.xi = I.xi)
    (U : StronglyContUnitaryGroup H) (hU : IsBorchersTranslation J U) :
    IsPosBorchersTranslation I U := by
  rcases hU with ⟨hpos, hfix, hdilM, hdilN, hJM, hJN, hcoc, hN_eq, hU2, hN_iff, hcomp⟩
  have hJM' (s : ℝ) (x : H) : I.modM.J ((U.U s).toClm (I.modM.J x)) = (U.U (-s)).toClm x := by
    have h := hJM s x
    rwa [hJ_modM_J, hJ_modM_J] at h
  have hJU (s : ℝ) : I.modM.jConjugate (U.U s).toClm = (U.U (-s)).toClm :=
    ContinuousLinearMap.ext (hJM' s)
  refine ⟨hpos, fun s => by rw [← hJ_xi]; exact hfix s, ?_, ?_, hJM', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    have h := hdilM (-t) s
    rw [neg_neg, hJ_modM_U (-t), hJ_modM_U t, neg_neg,
      show -2 * Real.pi * (-t) = 2 * Real.pi * t by ring] at h
    exact h
  · intro t s
    have h := congrArg I.modM.jConjugate (hdilN (-t) (-s))
    rw [neg_neg, hJ_modN_U (-t), hJ_modN_U t, neg_neg,
      jConj_mul, jConj_mul, I.modM.jConjugate_involutive, I.modM.jConjugate_involutive,
      hJU (-s), hJU, neg_neg] at h
    have harg : -(Real.exp (-2 * Real.pi * -t) * -s) = Real.exp (2 * Real.pi * t) * s := by
      rw [show -2 * Real.pi * -t = 2 * Real.pi * t by ring]; ring
    rwa [harg] at h
  · intro s x
    have h := congrArg I.modM.J (hJN (-s) (I.modM.J x))
    rw [hJ_modN_J, hJ_modN_J, I.modM.conjugation, I.modM.conjugation,
      hJM' (-s) (I.modN.J x), neg_neg, hJM' s x] at h
    exact h
  · intro t
    have h := congrArg I.modM.jConjugate (hcoc t)
    rw [hJ_modN_U (-t), hJ_modM_U t, neg_neg, hJU, jConj_mul,
      I.modM.jConjugate_involutive, standardModularData_J_unitary_comm I.modM (-t)] at h
    simpa only [neg_sub] using h
  · intro t
    have h := congrArg I.modM.jConjugate (hN_eq (-t))
    rw [hJ_modN_U (-t), hJ_modM_U (-t), neg_neg, I.modM.jConjugate_involutive,
      jConj_mul, jConj_mul, hJU 1, hJU (-1), neg_neg,
      standardModularData_J_unitary_comm I.modM t] at h
    exact h
  · intro x
    have h := congrArg I.modM.J (hU2 (I.modM.J x))
    rw [hJ_modN_J, hJ_modM_J, I.modM.conjugation, I.modM.conjugation, hJM' 2 x] at h
    exact h
  · intro a
    have h := hN_iff (I.modM.jConjugate a)
    rw [hJN_N, I.modM.jConjugate_involutive, hJM_M] at h
    rw [h]
    have h1 : I.modM.jConjugate
        ((U.U (-1)).toClm * I.modM.jConjugate a * (U.U 1).toClm) =
        (U.U 1).toClm * a * (U.U (-1)).toClm := by
      rw [jConj_mul, jConj_mul, hJU (-1), hJU 1, neg_neg, I.modM.jConjugate_involutive]
    constructor
    · intro hc
      have hm := I.modM.jConjugate_mem _ hc
      rwa [← h1]
    · intro hm
      have hc := I.modM.jConjugate_mem_commutant _ hm
      rw [← h1] at hc
      rwa [I.modM.jConjugate_involutive] at hc
  · intro s hs a ha
    have ha' : I.modM.jConjugate a ∈ J.M := by
      rw [hJM_M]; exact I.modM.jConjugate_mem_commutant a ha
    have h1 := hcomp s hs (I.modM.jConjugate a) ha'
    rw [hJM_M] at h1
    have h2 := I.modM.jConjugate_mem _ h1
    have h3 : I.modM.jConjugate ((U.U s).toClm * I.modM.jConjugate a * (U.U (-s)).toClm) =
        (U.U (-s)).toClm * a * (U.U s).toClm := by
      rw [jConj_mul, jConj_mul, hJU s, hJU (-s), neg_neg, I.modM.jConjugate_involutive]
    rwa [h3] at h2

private theorem pos_araki_zsido_half_sided_modular_translation
    (I : PosHalfSidedModularInclusion H) :
    ∃! U : StronglyContUnitaryGroup H, IsPosBorchersTranslation I U := by
  obtain ⟨J, hJM_M, hJN_N, hJ_modM_U, hJ_modM_J, hJ_modN_U, hJ_modN_J, hJ_xi⟩ :=
    exists_posToNegInclusion I
  obtain ⟨U, hU, huniq⟩ := araki_zsido_half_sided_modular_translation J
  refine ⟨U, isPosBorchersTranslation_of_isBorchersTranslation_posToNeg I J
    hJM_M hJN_N hJ_modM_U hJ_modM_J hJ_modN_U hJ_modN_J hJ_xi U hU,
    fun U' hU' => huniq U' (isBorchersTranslation_posToNeg_of_isPos I J
      hJM_M hJN_N hJ_modM_U hJ_modM_J hJ_modN_U hJ_modN_J hJ_xi U' hU')⟩

private theorem unitaryGroup_ext {G₁ G₂ : StronglyContUnitaryGroup H}
    (h : ∀ s : ℝ, (G₁.U s).toClm = (G₂.U s).toClm) : G₁ = G₂ := by
  cases G₁ with | mk f₁ z₁ a₁ c₁ =>
  cases G₂ with | mk f₂ z₂ a₂ c₂ =>
  congr
  funext s
  exact UnitaryOp.ext' (h s)

private theorem scalarPVMMeasureB_eq_of_stoneGroupB_eq {E₁ E₂ : BorelPVM H}
    (h : BorelPVM.stoneGroupB E₁ = BorelPVM.stoneGroupB E₂) (x : H) :
    BorelPVM.scalarPVMMeasureB E₁ x = BorelPVM.scalarPVMMeasureB E₂ x := by
  have hchar (E : BorelPVM H) (t : ℝ) :
      ∫ s : ℝ, Complex.exp ((t : ℂ) * (s : ℂ) * Complex.I) ∂(BorelPVM.scalarPVMMeasureB E x) =
        inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x) := by
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [expFun]
    congr 1
    ring
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real, hchar E₁ t, hchar E₂ t, h]

private theorem satisfiesSpectrumCondition2D_of_commuting_posGen
    [Nontrivial H] (U_neg U_pos : StronglyContUnitaryGroup H)
    (hpos_neg : HasPositiveGenerator U_neg) (hpos_pos : HasPositiveGenerator U_pos)
    (hcomm : ∀ a b : ℝ,
      (U_neg.U a).toClm * (U_pos.U b).toClm = (U_pos.U b).toClm * (U_neg.U a).toClm)
    (R : Poincare2DRep H)
    (hR : ∀ t x : ℝ, (R.rep ⟨t, x, 0⟩).toClm =
      (U_neg.U ((t + x) / 2)).toClm * (U_pos.U ((t - x) / 2)).toClm) :
    SatisfiesSpectrumCondition2D R := by
  let triv : StronglyContUnitaryGroup H :=
    { U := fun _ => UnitaryOp.one
      map_zero := rfl
      map_add := fun _ _ => by ext x; rfl
      strong_continuity := fun _ => continuous_const }
  let G : Fin 4 → StronglyContUnitaryGroup H := ![U_neg, U_pos, triv, triv]
  have hself (K : StronglyContUnitaryGroup H) (s t : ℝ) :
      (K.U s).toClm * (K.U t).toClm = (K.U t).toClm * (K.U s).toClm := by
    change (K.U s).toClm.comp (K.U t).toClm = (K.U t).toClm.comp (K.U s).toClm
    rw [← K.map_add, ← K.map_add, add_comm]
  have hG : PhysProof.CommutingGroups.Commuting G := by
    intro μ ν s t x
    have hclm : ((G μ).U s).toClm * ((G ν).U t).toClm =
        ((G ν).U t).toClm * ((G μ).U s).toClm := by
      fin_cases μ <;> fin_cases ν
      · exact hself U_neg s t
      · exact hcomm s t
      · rfl
      · rfl
      · exact (hcomm t s).symm
      · exact hself U_pos s t
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact congrArg (fun T : H →L[ℂ] H => T x) hclm
  obtain ⟨J⟩ := PhysProof.CommutingGroups.exists_joint G hG
  obtain ⟨E_neg, hsupp_neg, hstone_neg⟩ := hpos_neg
  obtain ⟨E_pos, hsupp_pos, hstone_pos⟩ := hpos_pos
  have hmarg_stone (i : Fin 4) : BorelPVM.stoneGroupB (J.pvm.marginalPVMB i) = G i := by
    refine unitaryGroup_ext fun s => ?_
    rw [PhysProof.CommutingGroups.group_eq_expOp (J.represents i) s]
    exact BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB' (J.pvm.marginalPVMB i) s
      (expFun_measurable s) (fun r => (BorelPVM.expFun_norm s r).le)
  have hnull (i : Fin 4) (E : BorelPVM H) (hsupp : BorelPVM.SupportedOnNonneg E)
      (hGi : BorelPVM.stoneGroupB E = G i) (x : H) :
      J.pvm.scalarMeasure x {p : Fin 4 → ℝ | p i < 0} = 0 := by
    have hmeas : Measurable (fun p : Fin 4 → ℝ => p i) := measurable_pi_apply i
    have h1 := BorelPVM4.scalarMeasure_pushforward J.pvm (fun p => p i) hmeas x
    have h2 : J.pvm.scalarMeasure x ((fun p : Fin 4 → ℝ => p i) ⁻¹' Iio (0 : ℝ)) =
        BorelPVM.scalarPVMMeasureB (J.pvm.marginalPVMB i) x (Iio (0 : ℝ)) := by
      rw [← Measure.map_apply hmeas measurableSet_Iio, ← h1]; rfl
    have hst : BorelPVM.stoneGroupB (J.pvm.marginalPVMB i) = BorelPVM.stoneGroupB E := by
      rw [hmarg_stone i, hGi]
    rw [show ({p : Fin 4 → ℝ | p i < 0} : Set (Fin 4 → ℝ)) =
        (fun p : Fin 4 → ℝ => p i) ⁻¹' Iio 0 from rfl,
      h2, scalarPVMMeasureB_eq_of_stoneGroupB_eq hst x]
    exact BorelPVM.scalarPVMMeasureB_Iio_eq_zero hsupp x
  have hproj_zero_of_sub (A : Set (Fin 4 → ℝ)) (hA : MeasurableSet A)
      (hsub : A ⊆ {p : Fin 4 → ℝ | p 0 < 0} ∪ {p : Fin 4 → ℝ | p 1 < 0}) :
      J.pvm.proj A hA = OrthogonalProjection.zero := by
    apply OrthogonalProjection.ext
    ext x
    have hm0 : J.pvm.scalarMeasure x A = 0 := by
      have hle := measure_mono (μ := J.pvm.scalarMeasure x) hsub
      have hun := measure_union_le (μ := J.pvm.scalarMeasure x)
        {p : Fin 4 → ℝ | p 0 < 0} {p : Fin 4 → ℝ | p 1 < 0}
      rw [hnull 0 E_neg hsupp_neg hstone_neg x, hnull 1 E_pos hsupp_pos hstone_pos x,
        add_zero] at hun
      exact nonpos_iff_eq_zero.mp (hle.trans hun)
    rw [BorelPVM4.scalarMeasure_apply J.pvm x A hA, ENNReal.ofReal_eq_zero] at hm0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hm0 (sq_nonneg _)))
  have hlinear_stone (c₀ c₁ : ℝ) (hφ : Measurable fun p : Fin 4 → ℝ => c₀ * p 0 + c₁ * p 1) :
      ∀ s : ℝ, ((BorelPVM.stoneGroupB (J.pvm.pushforward
          (fun p : Fin 4 → ℝ => c₀ * p 0 + c₁ * p 1) hφ)).U s).toClm =
        (U_neg.U (s * c₀)).toClm * (U_pos.U (s * c₁)).toClm := by
    intro s
    let φ : (Fin 4 → ℝ) → ℝ := fun p => c₀ * p 0 + c₁ * p 1
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB' _ s (expFun_measurable s)
      (fun r => (BorelPVM.expFun_norm s r).le),
      ← BorelPVM4.boundedOp_pushforward J.pvm φ hφ (expFun s) (expFun_measurable s)
        (fun r => (BorelPVM.expFun_norm s r).le)]
    let a : Fin 4 → ℝ := ![s * c₀, s * c₁, 0, 0]
    have hfeq : (expFun s ∘ φ) = PhysProof.CommutingGroups.phase a := by
      funext p
      simp only [Function.comp_apply, expFun, φ, PhysProof.CommutingGroups.phase,
        Fin.sum_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      congr 1; push_cast; ring
    rw [J.pvm.boundedOp_congr hfeq _ _
      (PhysProof.CommutingGroups.continuous_phase_right a).measurable
      (fun p => (PhysProof.CommutingGroups.norm_phase a p).le),
      ← PhysProof.CommutingGroups.translate_eq_boundedOp J a]
    simp only [PhysProof.CommutingGroups.translate, G, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    change (U_neg.U (s * c₀)).toClm * (U_pos.U (s * c₁)).toClm *
      (1 : H →L[ℂ] H) * (1 : H →L[ℂ] H) = _
    rw [mul_one, mul_one]
  let Φ : (Fin 4 → ℝ) → ℝ × ℝ := fun p => ((p 0 + p 1) / 2, (p 0 - p 1) / 2)
  have hΦ : Measurable Φ :=
    (((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2).prodMk
      (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).div_const 2)
  let E2 : BorelPVM2 H :=
    { proj := fun S hS => J.pvm.proj (Φ ⁻¹' S) (hS.preimage hΦ)
      proj_empty := (J.pvm.proj_congr Set.preimage_empty _ MeasurableSet.empty).trans
        J.pvm.proj_empty
      proj_univ := (J.pvm.proj_congr Set.preimage_univ _ MeasurableSet.univ).trans
        J.pvm.proj_univ
      proj_inter := fun S T hS hT => by
        rw [J.pvm.proj_congr Set.preimage_inter ((hS.inter hT).preimage hΦ)
          ((hS.preimage hΦ).inter (hT.preimage hΦ))]
        exact J.pvm.proj_inter _ _ _ _
      proj_iUnion_disjoint := fun f hf hdisj x => by
        have hdisjP : Pairwise (Disjoint on fun i => Φ ⁻¹' f i) :=
          fun i j hij => (hdisj hij).preimage Φ
        have h := J.pvm.proj_iUnion_disjoint _ (fun i => (hf i).preimage hΦ) hdisjP x
        rwa [J.pvm.proj_congr Set.preimage_iUnion.symm
          (MeasurableSet.iUnion fun i => (hf i).preimage hΦ)
          ((MeasurableSet.iUnion hf).preimage hΦ)] at h }
  refine ⟨E2, ?_, ?_, ?_, ?_⟩
  · have hφE : Measurable (fun p : Fin 4 → ℝ => (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1) :=
      (measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))
    have hEeq : E2.marginalEnergy =
        J.pvm.pushforward (fun p : Fin 4 → ℝ => (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1) hφE := by
      refine PhysProof.CommutingGroups.borelPVM_ext fun S hS => J.pvm.proj_congr ?_ _ _
      ext p; simp only [Set.mem_preimage, Φ]
      rw [show (p 0 + p 1) / 2 = (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1 by ring]
    rw [hEeq]
    refine unitaryGroup_ext fun s => ?_
    rw [hlinear_stone (1 / 2) (1 / 2) hφE s]
    change _ = (R.rep ⟨s * 1, s * 0, 0⟩).toClm
    rw [hR, show (s * 1 + s * 0) / 2 = s * (1 / 2) by ring,
      show (s * 1 - s * 0) / 2 = s * (1 / 2) by ring]
  · have hφP : Measurable (fun p : Fin 4 → ℝ => (1 / 2 : ℝ) * p 0 + (-(1 / 2) : ℝ) * p 1) :=
      (measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))
    have hPeq : E2.marginalMomentum =
        J.pvm.pushforward (fun p : Fin 4 → ℝ => (1 / 2 : ℝ) * p 0 + (-(1 / 2) : ℝ) * p 1) hφP := by
      refine PhysProof.CommutingGroups.borelPVM_ext fun S hS => J.pvm.proj_congr ?_ _ _
      ext p; simp only [Set.mem_preimage, Φ]
      rw [show (p 0 - p 1) / 2 = (1 / 2 : ℝ) * p 0 + (-(1 / 2) : ℝ) * p 1 by ring]
    rw [hPeq]
    refine unitaryGroup_ext fun s => ?_
    rw [hlinear_stone (1 / 2) (-(1 / 2)) hφP s]
    change _ = (R.rep ⟨s * 0, s * 1, 0⟩).toClm
    rw [hR, show (s * 0 + s * 1) / 2 = s * (1 / 2) by ring,
      show (s * 0 - s * 1) / 2 = s * (-(1 / 2)) by ring]
  · intro S hS hSc
    refine hproj_zero_of_sub (Φ ⁻¹' S) (hS.preimage hΦ) fun p hp => ?_
    have hnot : ¬ |(p 0 - p 1) / 2| ≤ (p 0 + p 1) / 2 := hSc hp
    by_contra hcontra
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hcontra
    exact hnot (abs_le.mpr ⟨by linarith, by linarith⟩)
  · intro t x hxt
    let c₀ : ℝ := (t + x) / 2
    let c₁ : ℝ := (t - x) / 2
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith [(abs_le.mp hxt).1]
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith [(abs_le.mp hxt).2]
    have hφ : Measurable (fun p : Fin 4 → ℝ => c₀ * p 0 + c₁ * p 1) :=
      (measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))
    refine ⟨J.pvm.pushforward (fun p : Fin 4 → ℝ => c₀ * p 0 + c₁ * p 1) hφ, ?_, ?_⟩
    · refine hproj_zero_of_sub _ (measurableSet_Iio.preimage hφ) fun p hp => ?_
      change c₀ * p 0 + c₁ * p 1 < 0 at hp
      by_contra hcontra
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hcontra
      have hge : 0 ≤ c₀ * p 0 + c₁ * p 1 :=
        add_nonneg (mul_nonneg hc₀ hcontra.1) (mul_nonneg hc₁ hcontra.2)
      linarith
    · refine unitaryGroup_ext fun s => ?_
      rw [hlinear_stone c₀ c₁ hφ s]
      change _ = (R.rep ⟨s * t, s * x, 0⟩).toClm
      rw [hR, show (s * t + s * x) / 2 = s * c₀ by dsimp only [c₀]; ring,
        show (s * t - s * x) / 2 = s * c₁ by dsimp only [c₁]; ring]

private theorem poincare2DRep_ext {R₁ R₂ : Poincare2DRep H}
    (h : ∀ g : Poincare2D, (R₁.rep g).toClm = (R₂.rep g).toClm) : R₁ = R₂ := by
  cases R₁ with | mk r₁ o₁ m₁ c₁ =>
  cases R₂ with | mk r₂ o₂ m₂ c₂ =>
  congr
  funext g
  exact UnitaryOp.ext' (h g)

private theorem poincare2D_decomp (g : Poincare2D) :
    g = (⟨(g.t + g.x) / 2, (g.t + g.x) / 2, 0⟩ : Poincare2D) *
      ⟨(g.t - g.x) / 2, -((g.t - g.x) / 2), 0⟩ * ⟨0, 0, g.rapidity⟩ := by
  apply poincare2D_ext
  · change g.t = (g.t + g.x) / 2 + (boost2D 0 ((g.t - g.x) / 2, -((g.t - g.x) / 2))).1 +
      (boost2D (0 + 0) (0, 0)).1
    rw [boost2D_zero, boost2D_map_zero]; ring
  · change g.x = (g.t + g.x) / 2 + (boost2D 0 ((g.t - g.x) / 2, -((g.t - g.x) / 2))).2 +
      (boost2D (0 + 0) (0, 0)).2
    rw [boost2D_zero, boost2D_map_zero]; ring
  · change g.rapidity = 0 + 0 + g.rapidity; ring

private theorem exists_poincare2DRep (P : TwoHalfSidedModularInclusions H)
    (U_neg U_pos : StronglyContUnitaryGroup H)
    (hU_neg : IsBorchersTranslation P.toNegInclusion U_neg)
    (hU_pos : IsPosBorchersTranslation P.toPosInclusion U_pos)
    (hcomm_u : ∀ a b : ℝ,
      (U_neg.U a).toClm * (U_pos.U b).toClm = (U_pos.U b).toClm * (U_neg.U a).toClm) :
    ∃ R : Poincare2DRep H, ∀ g : Poincare2D,
      (R.rep g).toClm =
        (U_neg.U ((g.t + g.x) / 2)).toClm * (U_pos.U ((g.t - g.x) / 2)).toClm *
          P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) := by
  let R : Poincare2DRep H :=
    { rep := fun g =>
        (U_neg.U ((g.t + g.x) / 2)).comp
          ((U_pos.U ((g.t - g.x) / 2)).comp (P.modM.D.unitaryOp (-g.rapidity / (2 * Real.pi))))
      map_one := by
        apply UnitaryOp.ext'
        change (U_neg.U ((0 + 0) / 2)).toClm * ((U_pos.U ((0 - 0) / 2)).toClm *
          P.modM.D.unitary (-0 / (2 * Real.pi))) = 1
        simp only [add_zero, sub_zero, zero_div, neg_zero, U_neg.map_zero, U_pos.map_zero,
          P.modM.D.unitary_zero]
        change (1 : H →L[ℂ] H) * (1 * 1) = 1
        rw [one_mul, one_mul]
      map_mul := fun g₁ g₂ => by
        have hmodM_U (t : ℝ) : P.toPosInclusion.modM.D.unitary t = P.modM.D.unitary t :=
          standardModularData_unitary_eq P.toPosInclusion.modM P.modM rfl rfl t
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hclm (g : Poincare2D) :
            (((U_neg.U ((g.t + g.x) / 2)).comp
              ((U_pos.U ((g.t - g.x) / 2)).comp
                (P.modM.D.unitaryOp (-g.rapidity / (2 * Real.pi))))).toClm) =
            (U_neg.U ((g.t + g.x) / 2)).toClm * (U_pos.U ((g.t - g.x) / 2)).toClm *
              P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) := by
          simp only [UnitaryOp.comp, mul_assoc]; rfl
        rw [hclm, hclm, hclm]
        set u₁ := (g₁.t + g₁.x) / 2
        set v₁ := (g₁.t - g₁.x) / 2
        set u₂ := (g₂.t + g₂.x) / 2
        set v₂ := (g₂.t - g₂.x) / 2
        set α₁ := -g₁.rapidity / (2 * Real.pi)
        set α₂ := -g₂.rapidity / (2 * Real.pi)
        have hα_neg : -2 * Real.pi * α₁ = g₁.rapidity := by
          dsimp only [α₁]; field_simp [h2pi]
        have hα_pos : 2 * Real.pi * α₁ = -g₁.rapidity := by
          dsimp only [α₁]; field_simp [h2pi]
        have hdil_neg : P.modM.D.unitary α₁ * (U_neg.U u₂).toClm * P.modM.D.unitary (-α₁) =
            (U_neg.U (Real.exp g₁.rapidity * u₂)).toClm := by
          have h := hU_neg.2.2.1 α₁ u₂
          rwa [hα_neg] at h
        have hdil_pos : P.modM.D.unitary α₁ * (U_pos.U v₂).toClm * P.modM.D.unitary (-α₁) =
            (U_pos.U (Real.exp (-g₁.rapidity) * v₂)).toClm := by
          have h := hU_pos.2.2.1 α₁ v₂
          rw [hmodM_U α₁, hmodM_U (-α₁), hα_pos] at h
          exact h
        have hu_mul : ((g₁ * g₂).t + (g₁ * g₂).x) / 2 = u₁ + Real.exp g₁.rapidity * u₂ := by
          change (g₁.t + (boost2D g₁.rapidity (g₂.t, g₂.x)).1 +
            (g₁.x + (boost2D g₁.rapidity (g₂.t, g₂.x)).2)) / 2 =
            (g₁.t + g₁.x) / 2 + Real.exp g₁.rapidity * ((g₂.t + g₂.x) / 2)
          simp only [boost2D, Real.cosh_eq, Real.sinh_eq]
          ring
        have hv_mul : ((g₁ * g₂).t - (g₁ * g₂).x) / 2 = v₁ + Real.exp (-g₁.rapidity) * v₂ := by
          change (g₁.t + (boost2D g₁.rapidity (g₂.t, g₂.x)).1 -
            (g₁.x + (boost2D g₁.rapidity (g₂.t, g₂.x)).2)) / 2 =
            (g₁.t - g₁.x) / 2 + Real.exp (-g₁.rapidity) * ((g₂.t - g₂.x) / 2)
          simp only [boost2D, Real.cosh_eq, Real.sinh_eq]
          ring
        have hr_mul : -(g₁ * g₂).rapidity / (2 * Real.pi) = α₁ + α₂ := by
          change -(g₁.rapidity + g₂.rapidity) / (2 * Real.pi) = _
          dsimp only [α₁, α₂]
          ring
        rw [hu_mul, hv_mul, hr_mul]
        have hadd_neg : (U_neg.U (u₁ + Real.exp g₁.rapidity * u₂)).toClm =
            (U_neg.U u₁).toClm * (U_neg.U (Real.exp g₁.rapidity * u₂)).toClm :=
          U_neg.map_add u₁ _
        have hadd_pos : (U_pos.U (v₁ + Real.exp (-g₁.rapidity) * v₂)).toClm =
            (U_pos.U v₁).toClm * (U_pos.U (Real.exp (-g₁.rapidity) * v₂)).toClm :=
          U_pos.map_add v₁ _
        rw [hadd_neg, hadd_pos, P.modM.D.unitary_add, ← hdil_neg, ← hdil_pos]
        calc
          (U_neg.U u₁).toClm * (P.modM.D.unitary α₁ * (U_neg.U u₂).toClm * P.modM.D.unitary (-α₁)) *
              ((U_pos.U v₁).toClm *
                (P.modM.D.unitary α₁ * (U_pos.U v₂).toClm * P.modM.D.unitary (-α₁))) *
              (P.modM.D.unitary α₁ * P.modM.D.unitary α₂)
            = (U_neg.U u₁).toClm *
                ((U_neg.U (Real.exp g₁.rapidity * u₂)).toClm * (U_pos.U v₁).toClm) *
                ((P.modM.D.unitary α₁ * (U_pos.U v₂).toClm * P.modM.D.unitary (-α₁)) *
                  (P.modM.D.unitary α₁ * P.modM.D.unitary α₂)) := by
                rw [hdil_neg]; simp only [mul_assoc]
          _ = (U_neg.U u₁).toClm *
                ((U_pos.U v₁).toClm * (U_neg.U (Real.exp g₁.rapidity * u₂)).toClm) *
                ((P.modM.D.unitary α₁ * (U_pos.U v₂).toClm * P.modM.D.unitary (-α₁)) *
                  (P.modM.D.unitary α₁ * P.modM.D.unitary α₂)) := by
                rw [hcomm_u]
          _ = (U_neg.U u₁).toClm * (U_pos.U v₁).toClm *
                (P.modM.D.unitary α₁ * (U_neg.U u₂).toClm *
                  (P.modM.D.unitary (-α₁) * P.modM.D.unitary α₁) * (U_pos.U v₂).toClm *
                  (P.modM.D.unitary (-α₁) * P.modM.D.unitary α₁) * P.modM.D.unitary α₂) := by
                rw [← hdil_neg]; simp only [mul_assoc]
          _ = (U_neg.U u₁).toClm * (U_pos.U v₁).toClm * P.modM.D.unitary α₁ *
                ((U_neg.U u₂).toClm * (U_pos.U v₂).toClm * P.modM.D.unitary α₂) := by
                rw [P.modM.D.unitary_neg_mul]; simp only [mul_one, mul_assoc]
      strong_continuity := fun ψ => by
        have hcont_dom : Continuous (fun g : Poincare2D => (g.t, g.x, g.rapidity)) :=
          continuous_induced_dom
        have hcont_t : Continuous (fun g : Poincare2D => g.t) :=
          continuous_fst.comp hcont_dom
        have hcont_x : Continuous (fun g : Poincare2D => g.x) :=
          (continuous_fst.comp continuous_snd).comp hcont_dom
        have hcont_r : Continuous (fun g : Poincare2D => g.rapidity) :=
          (continuous_snd.comp continuous_snd).comp hcont_dom
        have h1 : Continuous (fun g : Poincare2D =>
            ((scaledModularGroup P.modM (2 * Real.pi)).U g.rapidity).toClm ψ) :=
          PhysProof.CommutingGroups.continuous_group_apply
            (scaledModularGroup P.modM (2 * Real.pi)) hcont_r continuous_const
        have h2 : Continuous (fun g : Poincare2D =>
            (U_pos.U ((g.t - g.x) / 2)).toClm
              (((scaledModularGroup P.modM (2 * Real.pi)).U g.rapidity).toClm ψ)) :=
          PhysProof.CommutingGroups.continuous_group_apply U_pos
            ((hcont_t.sub hcont_x).div_const 2) h1
        exact PhysProof.CommutingGroups.continuous_group_apply U_neg
          ((hcont_t.add hcont_x).div_const 2) h2 }
  refine ⟨R, fun g => ?_⟩
  change (U_neg.U ((g.t + g.x) / 2)).toClm *
      ((U_pos.U ((g.t - g.x) / 2)).toClm * P.modM.D.unitary (-g.rapidity / (2 * Real.pi))) = _
  rw [mul_assoc]

private theorem isModularPoincare2DRep_of_formula (P : TwoHalfSidedModularInclusions H)
    (U_neg U_pos : StronglyContUnitaryGroup H)
    (hU_neg : IsBorchersTranslation P.toNegInclusion U_neg)
    (hU_pos : IsPosBorchersTranslation P.toPosInclusion U_pos)
    (hcomm_u : ∀ a b : ℝ,
      (U_neg.U a).toClm * (U_pos.U b).toClm = (U_pos.U b).toClm * (U_neg.U a).toClm)
    (R : Poincare2DRep H)
    (hrep_clm : ∀ g : Poincare2D,
      (R.rep g).toClm =
        (U_neg.U ((g.t + g.x) / 2)).toClm * (U_pos.U ((g.t - g.x) / 2)).toClm *
          P.modM.D.unitary (-g.rapidity / (2 * Real.pi))) :
    IsModularPoincare2DRep P U_neg U_pos R := by
  have : Nontrivial H := ⟨⟨P.xi, 0, fun h => by simpa [h] using P.norm_xi⟩⟩
  have hmodM_J (x : H) : P.toPosInclusion.modM.J x = P.modM.J x :=
    standardModularData_J_eq P.toPosInclusion.modM P.modM rfl rfl x
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hR_trans (t x : ℝ) :
      (R.rep ⟨t, x, 0⟩).toClm =
        (U_neg.U ((t + x) / 2)).toClm * (U_pos.U ((t - x) / 2)).toClm := by
    rw [hrep_clm]
    simp only [neg_zero, zero_div, P.modM.D.unitary_zero, mul_one]
  have hR_boost (t : ℝ) : (R.rep ⟨0, 0, -2 * Real.pi * t⟩).toClm = P.modM.D.unitary t := by
    rw [hrep_clm]
    have harg : -(-2 * Real.pi * t) / (2 * Real.pi) = t := by field_simp [h2pi]
    simp only [add_zero, sub_zero, zero_div, U_neg.map_zero, U_pos.map_zero, harg]
    change (1 : H →L[ℂ] H) * 1 * P.modM.D.unitary t = P.modM.D.unitary t
    rw [one_mul, one_mul]
  have hR_neg (s : ℝ) : (R.rep ⟨s, s, 0⟩).toClm = (U_neg.U s).toClm := by
    rw [hR_trans, show (s + s) / 2 = s by ring, show (s - s) / 2 = 0 by ring, U_pos.map_zero]
    exact mul_one _
  have hR_pos (s : ℝ) : (R.rep ⟨s, -s, 0⟩).toClm = (U_pos.U s).toClm := by
    rw [hR_trans, show (s + -s) / 2 = 0 by ring, show (s - -s) / 2 = s by ring, U_neg.map_zero]
    exact one_mul _
  refine ⟨hU_neg, hU_pos, ?_, hR_boost, hR_neg, hR_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hrep_clm]
    change (U_neg.U ((g.t + g.x) / 2)).toClm
      ((U_pos.U ((g.t - g.x) / 2)).toClm
        (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) P.xi)) = P.xi
    have hDxi : P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) P.xi = P.xi :=
      P.modM.fixes_xi (-g.rapidity / (2 * Real.pi))
    have hPxi : (U_pos.U ((g.t - g.x) / 2)).toClm P.xi = P.xi :=
      hU_pos.2.1 ((g.t - g.x) / 2)
    have hNxi : (U_neg.U ((g.t + g.x) / 2)).toClm P.xi = P.xi :=
      hU_neg.2.1 ((g.t + g.x) / 2)
    rw [hDxi, hPxi, hNxi]
  · intro g ψ
    rw [hrep_clm, hrep_clm]
    change P.modM.J ((U_neg.U ((g.t + g.x) / 2)).toClm
        ((U_pos.U ((g.t - g.x) / 2)).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) (P.modM.J ψ)))) =
      (U_neg.U ((-g.t + -g.x) / 2)).toClm
        ((U_pos.U ((-g.t - -g.x) / 2)).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) ψ))
    rw [show (-g.t + -g.x) / 2 = -((g.t + g.x) / 2) by ring,
      show (-g.t - -g.x) / 2 = -((g.t - g.x) / 2) by ring]
    have hJneg : P.modM.J ((U_neg.U ((g.t + g.x) / 2)).toClm
        ((U_pos.U ((g.t - g.x) / 2)).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) (P.modM.J ψ)))) =
        (U_neg.U (-((g.t + g.x) / 2))).toClm
          (P.modM.J ((U_pos.U ((g.t - g.x) / 2)).toClm
            (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) (P.modM.J ψ)))) := by
      have h := hU_neg.2.2.2.2.1 ((g.t + g.x) / 2)
        (P.modM.J ((U_pos.U ((g.t - g.x) / 2)).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) (P.modM.J ψ))))
      change P.modM.J ((U_neg.U ((g.t + g.x) / 2)).toClm
        (P.modM.J (P.modM.J ((U_pos.U ((g.t - g.x) / 2)).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) (P.modM.J ψ)))))) = _ at h
      rwa [P.modM.conjugation] at h
    rw [hJneg]
    have hJpos : P.modM.J ((U_pos.U ((g.t - g.x) / 2)).toClm
        (P.modM.J (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) ψ))) =
        (U_pos.U (-((g.t - g.x) / 2))).toClm
          (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) ψ) := by
      have h := hU_pos.2.2.2.2.1 ((g.t - g.x) / 2)
        (P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) ψ)
      rwa [hmodM_J, hmodM_J] at h
    rw [← standardModularData_J_unitary_apply P.modM (-g.rapidity / (2 * Real.pi)) ψ, hJpos]
  · intro a
    rw [hR_neg (-1), hR_neg 1]
    exact hU_neg.2.2.2.2.2.2.2.2.2.1 a
  · intro a
    have hpm : (R.rep ⟨-1, 1, 0⟩).toClm = (U_pos.U (-1)).toClm := by
      simpa only [neg_neg] using hR_pos (-1)
    rw [hR_pos 1, hpm]
    exact hU_pos.2.2.2.2.2.2.2.2.2.1 a
  · intro g hgx a ha
    set u := (g.t + g.x) / 2
    set v := (g.t - g.x) / 2
    set α := -g.rapidity / (2 * Real.pi)
    have hu_nn : 0 ≤ u := by dsimp only [u]; linarith [(abs_le.mp hgx).1]
    have hnv_nn : 0 ≤ -v := by dsimp only [v]; linarith [(abs_le.mp hgx).2]
    have hinv_clm : (R.rep g⁻¹).toClm =
        P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm * (U_neg.U (-u)).toClm := by
      have hmul1 : (R.rep g).toClm * (R.rep g⁻¹).toClm = 1 := by
        rw [← R.map_mul, mul_inv_cancel, R.map_one]; rfl
      have hmul2 : (P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm * (U_neg.U (-u)).toClm) *
          (R.rep g).toClm = 1 := by
        rw [hrep_clm]
        have hUn : (U_neg.U (-u)).toClm * (U_neg.U u).toClm = 1 := by
          change (U_neg.U (-u)).toClm.comp (U_neg.U u).toClm = 1
          rw [← U_neg.map_add, neg_add_cancel, U_neg.map_zero]; rfl
        have hUp : (U_pos.U (-v)).toClm * (U_pos.U v).toClm = 1 := by
          change (U_pos.U (-v)).toClm.comp (U_pos.U v).toClm = 1
          rw [← U_pos.map_add, neg_add_cancel, U_pos.map_zero]; rfl
        calc
          P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm * (U_neg.U (-u)).toClm *
              ((U_neg.U u).toClm * (U_pos.U v).toClm * P.modM.D.unitary α)
            = P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm *
                ((U_neg.U (-u)).toClm * (U_neg.U u).toClm) *
                (U_pos.U v).toClm * P.modM.D.unitary α := by simp only [mul_assoc]
          _ = P.modM.D.unitary (-α) * ((U_pos.U (-v)).toClm * (U_pos.U v).toClm) *
                P.modM.D.unitary α := by rw [hUn, mul_one]; simp only [mul_assoc]
          _ = P.modM.D.unitary (-α) * P.modM.D.unitary α := by rw [hUp, mul_one]
          _ = 1 := P.modM.D.unitary_neg_mul α
      calc
        (R.rep g⁻¹).toClm = 1 * (R.rep g⁻¹).toClm := (one_mul _).symm
        _ = (P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm * (U_neg.U (-u)).toClm) *
              ((R.rep g).toClm * (R.rep g⁻¹).toClm) := by rw [← hmul2, mul_assoc]
        _ = P.modM.D.unitary (-α) * (U_pos.U (-v)).toClm * (U_neg.U (-u)).toClm := by
              rw [hmul1, mul_one]
    have h1 : P.modM.D.unitary α * a * P.modM.D.unitary (-α) ∈ P.M :=
      P.modM.modular_covariance α a ha
    have h2 : (U_pos.U v).toClm * (P.modM.D.unitary α * a * P.modM.D.unitary (-α)) *
        (U_pos.U (-v)).toClm ∈ P.M := by
      have hp := hU_pos.2.2.2.2.2.2.2.2.2.2 (-v) hnv_nn _ h1
      rwa [neg_neg] at hp
    have h3 : (U_neg.U u).toClm *
        ((U_pos.U v).toClm * (P.modM.D.unitary α * a * P.modM.D.unitary (-α)) *
          (U_pos.U (-v)).toClm) * (U_neg.U (-u)).toClm ∈ P.M :=
      hU_neg.2.2.2.2.2.2.2.2.2.2 u hu_nn _ h2
    have hconj : (R.rep g).toClm * a * (R.rep g⁻¹).toClm =
        (U_neg.U u).toClm *
          ((U_pos.U v).toClm * (P.modM.D.unitary α * a * P.modM.D.unitary (-α)) *
            (U_pos.U (-v)).toClm) * (U_neg.U (-u)).toClm := by
      rw [hrep_clm, hinv_clm]
      simp only [mul_assoc]
      rfl
    rwa [hconj]
  · exact satisfiesSpectrumCondition2D_of_commuting_posGen U_neg U_pos
      hU_neg.1 hU_pos.1 hcomm_u R hR_trans

theorem two_halfSided_modular_inclusions_poincare2D
    (P : TwoHalfSidedModularInclusions H)
    (hcomm : BorchersShiftsCommute P) :
    ∃! R : Poincare2DRep H,
      ∃ U_neg U_pos : StronglyContUnitaryGroup H,
        IsModularPoincare2DRep P U_neg U_pos R := by
  obtain ⟨U_neg, hU_neg, hU_neg_uniq⟩ :=
    araki_zsido_half_sided_modular_translation P.toNegInclusion
  obtain ⟨U_pos, hU_pos, hU_pos_uniq⟩ :=
    pos_araki_zsido_half_sided_modular_translation P.toPosInclusion
  have hcomm_u := hcomm U_neg U_pos hU_neg hU_pos
  obtain ⟨R, hR_clm⟩ := exists_poincare2DRep P U_neg U_pos hU_neg hU_pos hcomm_u
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨R, ⟨U_neg, U_pos,
    isModularPoincare2DRep_of_formula P U_neg U_pos hU_neg hU_pos hcomm_u R hR_clm⟩, ?_⟩
  rintro R' ⟨U_neg', U_pos', hR'⟩
  have hUn : U_neg' = U_neg := hU_neg_uniq U_neg' hR'.1
  have hUp : U_pos' = U_pos := hU_pos_uniq U_pos' hR'.2.1
  obtain rfl := hUn
  obtain rfl := hUp
  refine poincare2DRep_ext fun g => ?_
  have h1 : (R'.rep g).toClm =
      (R'.rep ⟨(g.t + g.x) / 2, (g.t + g.x) / 2, 0⟩).toClm *
        (R'.rep ⟨(g.t - g.x) / 2, -((g.t - g.x) / 2), 0⟩).toClm *
        (R'.rep ⟨0, 0, g.rapidity⟩).toClm := by
    conv_lhs => rw [poincare2D_decomp g]
    rw [R'.map_mul, R'.map_mul]
  have harg : -2 * Real.pi * (-g.rapidity / (2 * Real.pi)) = g.rapidity := by
    field_simp [h2pi]
  have hboost : (R'.rep ⟨0, 0, g.rapidity⟩).toClm =
      P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) := by
    have h := hR'.2.2.2.1 (-g.rapidity / (2 * Real.pi))
    rwa [harg] at h
  rw [h1, hR'.2.2.2.2.1, hR'.2.2.2.2.2.1, hboost]
  exact (hR_clm g).symm

private theorem standardModularData_unitary_eq_conj
    (S₀ S₁ : StandardModularData H) (V : H ≃ₗᵢ[ℂ] H)
    (hM : S₁.M = conjVonNeumannAlgebra V S₀.M) (hxi : S₁.xi = V S₀.xi) (t : ℝ) :
    S₁.D.unitary t = V.conjStarAlgEquiv (S₀.D.unitary t) := by
  let D' : RealSpectralCalculus H :=
    { calculus :=
        { toFun := fun f => V.conjStarAlgEquiv (S₀.D.calculus f)
          map_one' := by rw [map_one, map_one]
          map_mul' := fun f g => by rw [map_mul, map_mul]
          map_zero' := by rw [map_zero, map_zero]
          map_add' := fun f g => by rw [map_add, map_add]
          commutes' := fun c => by rw [AlgHomClass.commutes S₀.D.calculus, AlgHomClass.commutes]
          map_star' := fun f => by rw [map_star, map_star] }
      nondegenerate := by
        have hVdense : Dense (V '' {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
            HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, S₀.D.calculus f k = h}) :=
          V.surjective.denseRange.dense_image V.continuous S₀.D.nondegenerate
        refine hVdense.mono ?_
        rintro _ ⟨_, ⟨f, hf, k, rfl⟩, rfl⟩
        refine ⟨f, hf, V k, ?_⟩
        change V (S₀.D.calculus f (V.symm (V k))) = V (S₀.D.calculus f k)
        rw [V.symm_apply_apply] }
  let J' : H ≃ₗᵢ⋆[ℂ] H :=
    { toFun := fun x => V (S₀.J (V.symm x))
      invFun := fun x => V (S₀.J (V.symm x))
      left_inv := fun x => by
        change V (S₀.J (V.symm (V (S₀.J (V.symm x))))) = x
        rw [V.symm_apply_apply, S₀.conjugation, V.apply_symm_apply]
      right_inv := fun x => by
        change V (S₀.J (V.symm (V (S₀.J (V.symm x))))) = x
        rw [V.symm_apply_apply, S₀.conjugation, V.apply_symm_apply]
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by simp only [map_smul, map_smulₛₗ]
      norm_map' := fun x => by
        change ‖V (S₀.J (V.symm x))‖ = ‖x‖
        rw [V.norm_map, S₀.J.norm_map, V.symm.norm_map] }
  let S' : StandardModularData H :=
    { M := conjVonNeumannAlgebra V S₀.M
      xi := V S₀.xi
      norm_xi := by rw [V.norm_map, S₀.norm_xi]
      cyclic := by
        have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ conjVonNeumannAlgebra V S₀.M ∧
              a (V S₀.xi) = h} =
            V '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S₀.M ∧ b S₀.xi = h} := by
          ext h
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
            refine ⟨b S₀.xi, ⟨b, hb, rfl⟩, ?_⟩
            change V (b S₀.xi) = V (b (V.symm (V S₀.xi)))
            rw [V.symm_apply_apply]
          · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
            refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
            change V (b (V.symm (V S₀.xi))) = V (b S₀.xi)
            rw [V.symm_apply_apply]
        rw [hset]
        exact V.surjective.denseRange.dense_image V.continuous S₀.cyclic
      separating := by
        rintro a ⟨b, hb, rfl⟩ h0
        have hb0 : b S₀.xi = 0 := by
          apply V.injective
          rw [map_zero]
          have h1 : V (b (V.symm (V S₀.xi))) = 0 := h0
          rwa [V.symm_apply_apply] at h1
        rw [S₀.separating b hb hb0, map_zero]
      D := D'
      J := J'
      conjugation := fun x => by
        change V (S₀.J (V.symm (V (S₀.J (V.symm x))))) = x
        rw [V.symm_apply_apply, S₀.conjugation, V.apply_symm_apply]
      tomita_graph := by
        let Φ : H × H ≃ₜ H × H := V.toHomeomorph.prodCongr V.toHomeomorph
        have hcore : {p : H × H | ∃ a : H →L[ℂ] H, a ∈ conjVonNeumannAlgebra V S₀.M ∧
              p = (a (V S₀.xi), (star a) (V S₀.xi))} =
            Φ '' {p : H × H | ∃ b : H →L[ℂ] H, b ∈ S₀.M ∧ p = (b S₀.xi, (star b) S₀.xi)} := by
          ext ⟨u, v⟩
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, hp⟩
            refine ⟨(b S₀.xi, (star b) S₀.xi), ⟨b, hb, rfl⟩, ?_⟩
            rw [hp]
            apply Prod.ext
            · change V (b S₀.xi) = V (b (V.symm (V S₀.xi)))
              rw [V.symm_apply_apply]
            · change V ((star b) S₀.xi) = (star (V.conjStarAlgEquiv b)) (V S₀.xi)
              rw [← map_star]
              change V ((star b) S₀.xi) = V ((star b) (V.symm (V S₀.xi)))
              rw [V.symm_apply_apply]
          · rintro ⟨_, ⟨b, hb, rfl⟩, hp⟩
            refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
            rw [← hp]
            apply Prod.ext
            · change V (b S₀.xi) = V (b (V.symm (V S₀.xi)))
              rw [V.symm_apply_apply]
            · change V ((star b) S₀.xi) = (star (V.conjStarAlgEquiv b)) (V S₀.xi)
              rw [← map_star]
              change V ((star b) S₀.xi) = V ((star b) (V.symm (V S₀.xi)))
              rw [V.symm_apply_apply]
        have hhg (u q : H) : (u, q) ∈ D'.halfGraph ↔ (V.symm u, V.symm q) ∈ S₀.D.halfGraph := by
          constructor
          · intro h
            have hc := V.symm.continuous.continuousAt.tendsto.comp h
            refine hc.congr fun n => ?_
            change V.symm (V (S₀.D.calculus (halfExponentialCutoff n) (V.symm u))) = _
            rw [V.symm_apply_apply]
          · intro h
            have hc := V.continuous.continuousAt.tendsto.comp h
            rwa [V.apply_symm_apply] at hc
        rw [hcore, ← Φ.image_closure, S₀.tomita_graph]
        ext ⟨u, v⟩
        constructor
        · rintro ⟨⟨x, y⟩, ⟨q, hq, hy⟩, hxy⟩
          have hu : V x = u := congrArg Prod.fst hxy
          have hv : V y = v := congrArg Prod.snd hxy
          have hy' : y = S₀.J q := hy
          refine ⟨V q, ?_, ?_⟩
          · change (u, V q) ∈ D'.halfGraph
            rw [hhg, ← hu, V.symm_apply_apply, V.symm_apply_apply]
            exact hq
          · rw [← hv, hy']
            change V (S₀.J q) = V (S₀.J (V.symm (V q)))
            rw [V.symm_apply_apply]
        · rintro ⟨q, hq, hv⟩
          change (u, q) ∈ D'.halfGraph at hq
          rw [hhg] at hq
          refine ⟨(V.symm u, V.symm v), ⟨V.symm q, hq, ?_⟩,
            Prod.ext (V.apply_symm_apply u) (V.apply_symm_apply v)⟩
          change V.symm v = S₀.J (V.symm q)
          have hv' : v = V (S₀.J (V.symm q)) := hv
          rw [hv', V.symm_apply_apply] }
  exact standardModularData_unitary_eq S₁ S' hM hxi t

private theorem poincare_comp_eq (g₁ g₂ : PoincareCover) :
    poincare 1 one_pos g₁ * poincare 1 one_pos g₂ = poincare 1 one_pos (g₁ * g₂) :=
  (poincare_mul 1 one_pos g₁ g₂).symm

private theorem poincare_pastNull_half_ne_one :
    poincare 1 one_pos (![1 / 2, -(1 / 2), 0, 0], 1) ≠ 1 := by
  intro h1
  let v : MinkowskiSpace := ![1 / 2, -(1 / 2), 0, 0]
  let ω := translationFrequency 1 one_pos v
  have hinner_cont : Continuous fun p : PauliJordan.Momentum =>
      inner ℝ (WithLp.toLp 2 v) (massShellEmbed 1 one_pos p) :=
    continuous_const.inner (massShellEmbed_continuous 1 one_pos)
  have hω_cont : Continuous ω := continuous_const.mul hinner_cont
  have hphase_cont : Continuous (UnboundedOperator.phaseSymbol ω 1) := by
    unfold UnboundedOperator.phaseSymbol
    fun_prop
  have hω0 : ω 0 = Real.pi := by
    unfold ω translationFrequency
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    have hE0 : onShellEnergy 1 one_pos 0 = 1 := by
      unfold onShellEnergy
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        one_pow, Real.sqrt_one]
    have h0 : massShellEmbed 1 one_pos 0 0 = 1 := hE0
    have h1' : massShellEmbed 1 one_pos 0 1 = 0 := rfl
    have h2' : massShellEmbed 1 one_pos 0 2 = 0 := rfl
    have h3' : massShellEmbed 1 one_pos 0 3 = 0 := rfl
    simp only [star_trivial, h0, h1', h2', h3', v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hp0 : UnboundedOperator.phaseSymbol ω 1 0 ≠ 1 := by
    unfold UnboundedOperator.phaseSymbol
    rw [hω0, one_mul, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  have hopen : IsOpen {p : PauliJordan.Momentum | UnboundedOperator.phaseSymbol ω 1 p ≠ 1} :=
    isOpen_ne.preimage hphase_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hp0
  have hvol_lt : volume (Metric.ball (0 : PauliJordan.Momentum) r) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have hmeas_lt : massShellMeasure 1 one_pos (Metric.ball (0 : PauliJordan.Momentum) r) < ⊤ := by
    calc massShellMeasure 1 one_pos (Metric.ball 0 r)
        ≤ ENNReal.ofReal (1 / (2 * 1)) * volume (Metric.ball (0 : PauliJordan.Momentum) r) :=
          massShellMeasure_le_smul_volume 1 one_pos (Metric.ball 0 r)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  let u : Lp ℂ 2 (massShellMeasure 1 one_pos) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hmeas_lt.ne (1 : ℂ)
  have hu_eq : oneParticleTranslation 1 one_pos v u = u := by
    have hfock := congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
      T (oneParticleEmbedding (OneParticleSpace 1 one_pos) u)) h1
    have hact : poincare 1 one_pos (v, 1) (oneParticleEmbedding (OneParticleSpace 1 one_pos) u) =
        oneParticleEmbedding (OneParticleSpace 1 one_pos)
          (oneParticleTranslation 1 one_pos v u) := by
      have h1p : poincareOneParticle 1 one_pos (v, 1) u =
          oneParticleTranslation 1 one_pos v u := by
        change oneParticleTranslation 1 one_pos v
            (lorentzPullback 1 one_pos (sl2c_to_lorentz 1) u) =
          oneParticleTranslation 1 one_pos v u
        have hl1 : lorentzPullback 1 one_pos (sl2c_to_lorentz 1) u = u := by
          have hpo := DFunLike.congr_fun (poincareOneParticle_one 1 one_pos) u
          change oneParticleTranslation 1 one_pos 0
            (lorentzPullback 1 one_pos (sl2c_to_lorentz 1) u) = u at hpo
          rwa [oneParticleTranslation_zero] at hpo
        rw [hl1]
      let u₁ : OneParticleSpace 1 one_pos := u
      change secondQuantization (OneParticleSpace 1 one_pos) (poincareOneParticle 1 one_pos (v, 1))
          (oneParticleEmbeddingCLM (OneParticleSpace 1 one_pos) u₁) =
        oneParticleEmbeddingCLM (OneParticleSpace 1 one_pos) (oneParticleTranslation 1 one_pos v u₁)
      rw [oneParticleEmbeddingCLM_apply, oneParticleEmbeddingCLM_apply,
        secondQuantization_pureFock]
      have h1p' : poincareOneParticle 1 one_pos (v, 1) u₁ =
          oneParticleTranslation 1 one_pos v u₁ := h1p
      simp_rw [h1p']
    rw [hact] at hfock
    exact (oneParticleEmbedding (OneParticleSpace 1 one_pos)).injective hfock
  have hae : ∀ᵐ p ∂(massShellMeasure 1 one_pos),
      UnboundedOperator.phaseSymbol ω 1 p * u p = u p := by
    have hphase_ae := UnboundedOperator.phaseL2_coeFn ω hω_cont.measurable 1 u
    have hEq : (UnboundedOperator.phaseL2 ω hω_cont.measurable 1 u :
        Lp ℂ 2 (massShellMeasure 1 one_pos)) = u := hu_eq
    filter_upwards [hphase_ae] with p hp
    rw [← hp, hEq]
  have hfalse : ∀ᵐ p ∂(massShellMeasure 1 one_pos),
      p ∉ Metric.ball (0 : PauliJordan.Momentum) r := by
    have hind_ae : (u : PauliJordan.Momentum → ℂ) =ᵐ[massShellMeasure 1 one_pos]
        (Metric.ball (0 : PauliJordan.Momentum) r).indicator fun _ => (1 : ℂ) :=
      indicatorConstLp_coeFn
    filter_upwards [hae, hind_ae] with p hp hind
    intro hmem
    have hu1 : u p = 1 := by rw [hind, Set.indicator_of_mem hmem]
    rw [hu1, mul_one] at hp
    exact hr_sub hmem hp
  have hmeas0 : massShellMeasure 1 one_pos (Metric.ball (0 : PauliJordan.Momentum) r) = 0 := by
    rw [ae_iff] at hfalse
    have hset : {a : PauliJordan.Momentum | ¬ a ∉ Metric.ball (0 : PauliJordan.Momentum) r} =
        Metric.ball (0 : PauliJordan.Momentum) r := by
      ext p; exact not_not
    rwa [hset] at hfalse
  have hpos : 0 < massShellMeasure 1 one_pos (Metric.ball (0 : PauliJordan.Momentum) r) :=
    (Metric.isOpen_ball (x := (0 : PauliJordan.Momentum)) (ε := r)).measure_pos
      (massShellMeasure 1 one_pos) (Metric.nonempty_ball.mpr hr_pos)
  exact hpos.ne' hmeas0

private theorem freeScalar_U_pos_eq
    (U_pos : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos))
    (hU_pos : IsPosBorchersTranslation freeScalarTwoWedgeInclusions.toPosInclusion U_pos)
    (s : ℝ) :
    (U_pos.U s).toClm = poincare 1 one_pos (![s, -s, 0, 0], 1) := by
  let I := freeScalarTwoWedgeInclusions.toPosInclusion
  let S₀ := wedgeStandardModularData 1 one_pos
  let V := poincareFockEquiv 1 one_pos (poincTrans' (pastNullRightShift 1))
  have hM_eq (t : ℝ) : I.modM.D.unitary t = poincare 1 one_pos (poincBoost' (-2 * Real.pi * t)) :=
    (standardModularData_unitary_eq I.modM S₀ rfl rfl t).trans
      (ContinuousLinearMap.ext (bisognano_wichmann_modular_flow 1 one_pos t))
  have hN_M : I.modN.M = conjVonNeumannAlgebra V S₀.M :=
    shiftedWedgeVN_eq_conj 1 one_pos (pastNullRightShift 1)
  have hN_xi : I.modN.xi = V S₀.xi := (secondQuantization_vacuum _ _).symm
  have htrans_mul (a b : ℝ) :
      poincTrans' (pastNullRightShift a) * poincTrans' (pastNullRightShift b) =
        poincTrans' (pastNullRightShift (a + b)) := by
    apply Prod.ext
    · change pastNullRightShift a + lorentzAction (sl2c_to_lorentz 1) (pastNullRightShift b) =
        pastNullRightShift (a + b)
      rw [map_one]
      change pastNullRightShift a +
        (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (pastNullRightShift b) =
        pastNullRightShift (a + b)
      rw [Matrix.one_mulVec]
      ext i
      fin_cases i
      · change -a + -b = -(a + b); ring
      · change a + b = a + b; rfl
      · change (0 : ℝ) + 0 = 0; ring
      · change (0 : ℝ) + 0 = 0; ring
    · exact mul_one (1 : SL2C)
  have htrans_inv (a : ℝ) :
      (poincTrans' (pastNullRightShift a))⁻¹ = poincTrans' (pastNullRightShift (-a)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [htrans_mul, add_neg_cancel]
    apply Prod.ext
    · change pastNullRightShift 0 = 0
      ext i; fin_cases i <;> simp [pastNullRightShift]
    · rfl
  have hboost_mul (a b : ℝ) : poincBoost' a * poincBoost' b = poincBoost' (a + b) := by
    apply Prod.ext
    · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost a)) 0 = 0
      simp [lorentzAction]
    · change xBoost a * xBoost b = xBoost (a + b)
      rw [xBoost_add]
  have hgt (r : ℝ) (hr : -1 < r) :
      (U_pos.U r).toClm = poincare 1 one_pos (poincTrans' ![r, -r, 0, 0]) := by
    let t : ℝ := Real.log (1 + r) / (2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harg : Real.exp (2 * Real.pi * t) - 1 = r := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ h2pi, Real.exp_log (by linarith)]
      ring
    have hcoc := hU_pos.2.2.2.2.2.2.1 t
    rw [harg] at hcoc
    rw [hcoc, standardModularData_unitary_eq_conj S₀ I.modN V hN_M hN_xi t, hM_eq (-t)]
    have hbw : S₀.D.unitary t = poincare 1 one_pos (poincBoost' (-2 * Real.pi * t)) :=
      ContinuousLinearMap.ext (bisognano_wichmann_modular_flow 1 one_pos t)
    have hVconj : V.conjStarAlgEquiv (S₀.D.unitary t) =
        poincare 1 one_pos (poincTrans' (pastNullRightShift 1)) *
          poincare 1 one_pos (poincBoost' (-2 * Real.pi * t)) *
          poincare 1 one_pos (poincTrans' (pastNullRightShift (-1))) := by
      ext ψ
      change poincare 1 one_pos (poincTrans' (pastNullRightShift 1))
          (S₀.D.unitary t (poincare 1 one_pos (poincTrans' (pastNullRightShift 1))⁻¹ ψ)) = _
      rw [hbw, htrans_inv 1]
      rfl
    rw [hVconj]
    have hneg : -2 * Real.pi * (-t) = 2 * Real.pi * t := by ring
    rw [hneg, poincare_comp_eq, poincare_comp_eq, poincare_comp_eq]
    refine congrArg (poincare 1 one_pos) ?_
    rw [mul_assoc (poincTrans' (pastNullRightShift 1)),
      poincare_xBoost_conj_pastNullShift (-2 * Real.pi * t) (-1),
      ← mul_assoc (poincTrans' (pastNullRightShift 1)),
      mul_assoc (poincTrans' (pastNullRightShift 1) * _),
      hboost_mul, show -2 * Real.pi * t + 2 * Real.pi * t = 0 by ring, htrans_mul]
    have hboost0 : poincBoost' 0 = 1 := by
      apply Prod.ext
      · rfl
      · exact xBoost_zero
    rw [hboost0, mul_one]
    have hval : 1 + Real.exp (-(-2 * Real.pi * t)) * -1 = -r := by
      rw [show -(-2 * Real.pi * t) = 2 * Real.pi * t by ring]
      linarith
    rw [hval]
    apply Prod.ext
    · change pastNullRightShift (-r) = ![r, -r, 0, 0]
      ext i; fin_cases i <;> simp [pastNullRightShift]
    · rfl
  by_cases hs : -1 < s
  · exact hgt s hs
  · have hns : -1 < -s := by linarith
    have h1 := hgt (-s) hns
    have hUinv : (U_pos.U s).toClm * (U_pos.U (-s)).toClm = 1 := by
      change (U_pos.U s).toClm.comp (U_pos.U (-s)).toClm = 1
      rw [← U_pos.map_add, add_neg_cancel, U_pos.map_zero]; rfl
    have hPinv : poincare 1 one_pos (poincTrans' ![-s, -(-s), 0, 0]) *
        poincare 1 one_pos (poincTrans' ![s, -s, 0, 0]) = 1 := by
      rw [poincare_comp_eq]
      have hprod : poincTrans' ![-s, -(-s), 0, 0] * poincTrans' ![s, -s, 0, 0] = 1 := by
        apply Prod.ext
        · change ![-s, -(-s), 0, 0] + lorentzAction (sl2c_to_lorentz 1) ![s, -s, 0, 0] = 0
          rw [map_one]
          change ![-s, -(-s), 0, 0] +
            (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec ![s, -s, 0, 0] = 0
          rw [Matrix.one_mulVec]
          ext i
          fin_cases i <;> simp
        · exact mul_one (1 : SL2C)
      rw [hprod, poincare_one]
      rfl
    calc (U_pos.U s).toClm
        = (U_pos.U s).toClm * 1 := (mul_one _).symm
      _ = (U_pos.U s).toClm *
            (poincare 1 one_pos (poincTrans' ![-s, -(-s), 0, 0]) *
              poincare 1 one_pos (poincTrans' ![s, -s, 0, 0])) := by rw [hPinv]
      _ = ((U_pos.U s).toClm * (U_pos.U (-s)).toClm) *
            poincare 1 one_pos (poincTrans' ![s, -s, 0, 0]) := by rw [← h1, mul_assoc]
      _ = poincare 1 one_pos (![s, -s, 0, 0], 1) := by rw [hUinv, one_mul]; rfl

private theorem poincare2DRep_nontrivial_of_negShift (R : Poincare2DRep H)
    (h1 : (R.rep ⟨1, 1, 0⟩).toClm ≠ 1)
    (he : (R.rep ⟨Real.exp 1 - 1, Real.exp 1 - 1, 0⟩).toClm ≠ 1) :
    (R.rep ⟨1, 0, 0⟩).toClm ≠ 1 ∧
    (R.rep ⟨0, 1, 0⟩).toClm ≠ 1 ∧
    (R.rep ⟨0, 0, 1⟩).toClm ≠ 1 := by
  have hconj (r t x : ℝ) :
      (R.rep ⟨0, 0, r⟩).toClm * (R.rep ⟨t, x, 0⟩).toClm * (R.rep ⟨0, 0, -r⟩).toClm =
        (R.rep ⟨Real.cosh r * t + Real.sinh r * x,
          Real.sinh r * t + Real.cosh r * x, 0⟩).toClm := by
    rw [← R.map_mul, ← R.map_mul]
    congr 2
    apply poincare2D_ext
    · change 0 + (boost2D r (t, x)).1 + (boost2D (r + 0) (0, 0)).1 = _
      rw [boost2D_map_zero, zero_add, add_zero]; rfl
    · change 0 + (boost2D r (t, x)).2 + (boost2D (r + 0) (0, 0)).2 = _
      rw [boost2D_map_zero, zero_add, add_zero]; rfl
    · change r + 0 + -r = 0; ring
  have hadd (t₁ x₁ t₂ x₂ : ℝ) :
      (R.rep ⟨t₁, x₁, 0⟩).toClm * (R.rep ⟨t₂, x₂, 0⟩).toClm =
        (R.rep ⟨t₁ + t₂, x₁ + x₂, 0⟩).toClm := by
    rw [← R.map_mul]
    congr 2
    apply poincare2D_ext
    · change t₁ + (boost2D 0 (t₂, x₂)).1 = t₁ + t₂
      rw [boost2D_zero]
    · change x₁ + (boost2D 0 (t₂, x₂)).2 = x₁ + x₂
      rw [boost2D_zero]
    · change (0 : ℝ) + 0 = 0; ring
  have hneg_one (t x : ℝ) (h : (R.rep ⟨t, x, 0⟩).toClm = 1) :
      (R.rep ⟨-t, -x, 0⟩).toClm = 1 := by
    have hm := hadd (-t) (-x) t x
    rw [neg_add_cancel, neg_add_cancel, show (⟨0, 0, 0⟩ : Poincare2D) = 1 from rfl,
      R.map_one, h, mul_one] at hm
    exact hm
  have hboost_one (r : ℝ) :
      (R.rep ⟨0, 0, r⟩).toClm * (R.rep ⟨0, 0, -r⟩).toClm = 1 := by
    rw [← R.map_mul]
    have h0 : (⟨0, 0, r⟩ : Poincare2D) * ⟨0, 0, -r⟩ = 1 := by
      apply poincare2D_ext
      · change 0 + (boost2D r (0, 0)).1 = 0; rw [boost2D_map_zero, add_zero]
      · change 0 + (boost2D r (0, 0)).2 = 0; rw [boost2D_map_zero, add_zero]
      · change r + -r = 0; ring
    rw [h0, R.map_one]; rfl
  let r : ℝ := Real.log ((1 + Real.sqrt 5) / 2)
  have hsr : Real.sinh r = 1 / 2 := by
    have hpos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : (1 + Real.sqrt 5) / 2 ≠ 0 := hpos.ne'
    field_simp [hne]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro ht1
    have hpos : (R.rep ⟨Real.cosh r, 1 / 2, 0⟩).toClm = 1 := by
      have hc := hconj r 1 0
      rw [ht1, mul_one, hboost_one, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
        hsr] at hc
      exact hc.symm
    have hneg : (R.rep ⟨Real.cosh r, -(1 / 2), 0⟩).toClm = 1 := by
      have hc := hconj (-r) 1 0
      rw [ht1, mul_one, hboost_one, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
        Real.cosh_neg, Real.sinh_neg, hsr] at hc
      exact hc.symm
    have hx1 : (R.rep ⟨0, 1, 0⟩).toClm = 1 := by
      have hm := hadd (Real.cosh r) (1 / 2) (-Real.cosh r) (1 / 2)
      have hneg' := hneg_one (Real.cosh r) (-(1 / 2)) hneg
      rw [neg_neg] at hneg'
      rw [hpos, hneg', mul_one, add_neg_cancel, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hm
      exact hm.symm
    have hm := hadd 1 0 0 1
    rw [ht1, hx1, mul_one, add_zero, zero_add] at hm
    exact h1 hm.symm
  · intro hx1
    have hpos : (R.rep ⟨1 / 2, Real.cosh r, 0⟩).toClm = 1 := by
      have hc := hconj r 0 1
      rw [hx1, mul_one, hboost_one, mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        hsr] at hc
      exact hc.symm
    have hneg : (R.rep ⟨-(1 / 2), Real.cosh r, 0⟩).toClm = 1 := by
      have hc := hconj (-r) 0 1
      rw [hx1, mul_one, hboost_one, mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        Real.cosh_neg, Real.sinh_neg, hsr] at hc
      exact hc.symm
    have ht1 : (R.rep ⟨1, 0, 0⟩).toClm = 1 := by
      have hm := hadd (1 / 2) (Real.cosh r) (1 / 2) (-Real.cosh r)
      have hneg' := hneg_one (-(1 / 2)) (Real.cosh r) hneg
      rw [neg_neg] at hneg'
      rw [hpos, hneg', mul_one, add_neg_cancel, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hm
      exact hm.symm
    have hm := hadd 1 0 0 1
    rw [ht1, hx1, mul_one, add_zero, zero_add] at hm
    exact h1 hm.symm
  · intro hb1
    have hbm1 : (R.rep ⟨0, 0, -1⟩).toClm = 1 := by
      have hb := hboost_one 1
      rwa [hb1, one_mul] at hb
    have hc := hconj 1 1 1
    rw [hb1, hbm1, one_mul, mul_one] at hc
    have hcs : Real.cosh 1 * 1 + Real.sinh 1 * 1 = Real.exp 1 := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hsc : Real.sinh 1 * 1 + Real.cosh 1 * 1 = Real.exp 1 := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcs, hsc] at hc
    have hdiff := hadd (Real.exp 1) (Real.exp 1) (-1) (-1)
    have hinv : (R.rep ⟨1, 1, 0⟩).toClm * (R.rep ⟨-1, -1, 0⟩).toClm = 1 := by
      rw [hadd, add_neg_cancel, show (⟨0, 0, 0⟩ : Poincare2D) = 1 from rfl, R.map_one]; rfl
    rw [← hc, hinv, show Real.exp 1 + -1 = Real.exp 1 - 1 by ring] at hdiff
    exact he hdiff.symm

private theorem translationSL2R_mul (a b : ℝ) :
    translationSL2R a * translationSL2R b = translationSL2R (a + b) := by
  apply Subtype.ext
  change (translationSL2R a).val * (translationSL2R b).val = (translationSL2R (a + b)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [translationSL2R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private theorem dilationSL2R_conj_translationSL2R (a b : ℝ) :
    dilationSL2R a * translationSL2R b * dilationSL2R (-a) =
      translationSL2R (Real.exp a * b) := by
  apply Subtype.ext
  change (dilationSL2R a).val * (translationSL2R b).val * (dilationSL2R (-a)).val =
    (translationSL2R (Real.exp a * b)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dilationSL2R, translationSL2R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_neg]
  · rw [← Real.exp_add, show a / 2 + -a / 2 = 0 by ring, Real.exp_zero]
  · rw [mul_right_comm, ← Real.exp_add, show a / 2 + a / 2 = a by ring]
  · rw [← Real.exp_add, show -a / 2 + a / 2 = 0 by ring, Real.exp_zero]

private theorem chiralRegionVN_not_le_of_disjoint_open
    {O₁ O₂ : Set ℝ} (hO₁ : IsOpen O₁) (hne : O₁.Nonempty) (hdisj : Disjoint O₁ O₂) :
    ¬ (chiralRegionVN O₁ ≤ chiralRegionVN O₂) := by
  intro hle
  obtain ⟨c, hc⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO₁ c hc
  let r : ℝ := δ / 2
  have hr : 0 < r := by positivity
  have hcb_sub : Metric.closedBall c r ⊆ O₁ :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let f : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf_cs : HasCompactSupport (f : ℝ → ℝ) := b.hasCompactSupport
  have hf_ts : tsupport (f : ℝ → ℝ) ⊆ O₁ := b.tsupport_eq.symm ▸ hcb_sub
  let gfun : ℝ → ℝ := fun x => (x - c) * b x
  have hg_cs : HasCompactSupport gfun := b.hasCompactSupport.mul_left
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) gfun := (contDiff_id.sub contDiff_const).mul b.contDiff
  let g : ChiralTestFn := hg_cs.toSchwartzMap hg_cd
  have hg_ts : tsupport (g : ℝ → ℝ) ⊆ O₁ := by
    refine (closure_mono (fun x hx => ?_)).trans hf_ts
    intro hfx
    apply hx
    change (x - c) * b x = 0
    have hbx : b x = 0 := hfx
    rw [hbx, mul_zero]
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  let v : ChiralOneParticleSpace := chiralOneParticleMap g
  have hgen_mem (w : ChiralOneParticleSpace) (hw : w ∈ chiralRegionOneParticle O₁) (s : ℝ) :
      ((segalUnitaryGroup w).U s).toClm ∈ chiralRegionVN O₁ :=
    PhysProof.Analysis.ModularTheory.BorelSpectralBridge.le_bicommutantVN (chiralRegionAlg O₁)
      (StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ _ ⟨w, hw, s, rfl⟩))
  have him_pos : 0 < (inner ℂ u v).im := by
    rw [chiralOneParticleMap_im_inner f g]
    let hfun : ℝ → ℝ := fun x => (x - c) * (f x) ^ 2
    have hderiv_g (x : ℝ) : HasDerivAt (g : ℝ → ℝ) (f x + (x - c) * deriv (f : ℝ → ℝ) x) x := by
      have hd : HasDerivAt (fun y : ℝ => (y - c) * f y)
          (1 * f x + (x - c) * deriv (f : ℝ → ℝ) x) x :=
        ((hasDerivAt_id' x).sub_const c).mul f.differentiableAt.hasDerivAt
      rwa [one_mul] at hd
    have hderiv_h (x : ℝ) :
        HasDerivAt hfun ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) x := by
      have hd2 : HasDerivAt (fun y : ℝ => (f y) ^ 2) (2 * f x * deriv (f : ℝ → ℝ) x) x := by
        refine (f.differentiableAt.hasDerivAt.pow 2).congr_deriv ?_; ring
      refine (((hasDerivAt_id' x).sub_const c).mul hd2).congr_deriv ?_; ring
    have hpt (x : ℝ) :
        f x * deriv (g : ℝ → ℝ) x =
          (1 / 2) * (f x) ^ 2 +
            (1 / 2) * ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) := by
      rw [(hderiv_g x).deriv]; ring
    have hf2_cs : HasCompactSupport (fun x : ℝ => (f x) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
      by_contra hnot
      have hfx0 : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
      apply hx
      simp only [hfx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hf2_int : Integrable (fun x : ℝ => (f x) ^ 2) volume :=
      (f.continuous.pow 2).integrable_of_hasCompactSupport hf2_cs
    have hdh_int :
        Integrable (fun x : ℝ => (f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) volume := by
      have hcs_dh : HasCompactSupport
          (fun x : ℝ => (f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) := by
        refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
        by_contra hnot
        have hfx0 : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
        apply hx
        simp only [hfx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, add_zero]
      have hcont_df : Continuous (fun x : ℝ => deriv (f : ℝ → ℝ) x) :=
        f.smooth'.continuous_deriv (by simp)
      have hcont_dh : Continuous
          (fun x : ℝ => (f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) :=
        (f.continuous.pow 2).add
          (((continuous_const.mul (continuous_id.sub continuous_const)).mul f.continuous).mul
            hcont_df)
      exact hcont_dh.integrable_of_hasCompactSupport hcs_dh
    have hh_top : Tendsto hfun atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (c + r + 1)] with x hx
      have hbx : b x = 0 := b.zero_of_le_dist
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      change (0 : ℝ) = (x - c) * (b x) ^ 2
      rw [hbx]; ring
    have hh_bot : Tendsto hfun atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (c - r - 1)] with x hx
      have hbx : b x = 0 := b.zero_of_le_dist
        (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      change (0 : ℝ) = (x - c) * (b x) ^ 2
      rw [hbx]; ring
    have hint_dh0 :
        ∫ x : ℝ, ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x) = 0 := by
      have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv_h hdh_int hh_bot hh_top
      rwa [sub_self] at h
    have hint_eq : ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x = (1 / 2) * ∫ x : ℝ, (f x) ^ 2 := by
      calc ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x
          = ∫ x : ℝ, ((1 / 2) * (f x) ^ 2 +
              (1 / 2) * ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x)) :=
              integral_congr_ae (ae_of_all _ hpt)
        _ = (∫ x : ℝ, (1 / 2) * (f x) ^ 2) +
              (∫ x : ℝ, (1 / 2) * ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x)) :=
              integral_add (hf2_int.const_mul _) (hdh_int.const_mul _)
        _ = (1 / 2) * (∫ x : ℝ, (f x) ^ 2) +
              (1 / 2) * (∫ x : ℝ, ((f x) ^ 2 + 2 * (x - c) * f x * deriv (f : ℝ → ℝ) x)) := by
              rw [integral_const_mul, integral_const_mul]
        _ = (1 / 2) * ∫ x : ℝ, (f x) ^ 2 := by rw [hint_dh0, mul_zero, add_zero]
    rw [hint_eq]
    have hf2_pos : 0 < ∫ x : ℝ, (f x) ^ 2 := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x)) hf2_int]
      have hsub_supp : Metric.ball c (r / 2) ⊆ Function.support (fun x : ℝ => (f x) ^ 2) := by
        intro x hx
        have hfx : f x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp only [Function.mem_support, hfx, one_pow, ne_eq, one_ne_zero, not_false_eq_true]
      exact (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr (by positivity))).trans_le (measure_mono hsub_supp)
    positivity
  let t : ℝ := Real.pi / (2 * (inner ℂ u v).im)
  have hA : ((segalUnitaryGroup u).U t).toClm ∈ chiralRegionVN O₁ :=
    hgen_mem u ⟨f, hf_cs, hf_ts, rfl⟩ t
  have hB : ((segalUnitaryGroup v).U 1).toClm ∈ chiralRegionVN O₁ :=
    hgen_mem v ⟨g, hg_cs, hg_ts, rfl⟩ 1
  have hcomm_AB :
      Commute (((segalUnitaryGroup u).U t).toClm) (((segalUnitaryGroup v).U 1).toClm) :=
    chiralRegionVN_locality hdisj hA (hle hB)
  let ψ : ChiralFockSpace :=
    ((segalUnitaryGroup v).U 1).toClm
      (((segalUnitaryGroup u).U t).toClm (FreeField.CoherentStatesWeyl.expVec 0))
  have hweyl :
      ((segalUnitaryGroup u).U t).toClm
          (((segalUnitaryGroup v).U 1).toClm (FreeField.CoherentStatesWeyl.expVec 0)) =
        Complex.exp (Complex.I * ((-2 * t * 1 * (inner ℂ u v).im : ℝ) : ℂ)) • ψ := by
    dsimp only [ψ]
    rw [FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec v 0 1, map_smul,
      FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec u _ t,
      FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec u 0 t, map_smul,
      FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec v _ 1,
      smul_smul, smul_smul, smul_smul]
    have hvec : (0 : ChiralOneParticleSpace) + (Complex.I * ((1 : ℝ) : ℂ)) • v +
          (Complex.I * (t : ℂ)) • u =
        0 + (Complex.I * (t : ℂ)) • u + (Complex.I * ((1 : ℝ) : ℂ)) • v := by abel
    rw [hvec]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right]
    have hsub : inner ℂ u v - inner ℂ v u = 2 * Complex.I * ((inner ℂ u v).im : ℂ) := by
      rw [← inner_conj_symm v u]
      have hc := Complex.sub_conj (inner ℂ u v)
      push_cast at hc
      linear_combination hc
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (t : ℂ) * (1 : ℂ) * (inner ℂ u v - inner ℂ v u) * hI2 -
      (t : ℂ) * (1 : ℂ) * hsub
  have hphase : Complex.exp (Complex.I * ((-2 * t * 1 * (inner ℂ u v).im : ℝ) : ℂ)) = -1 := by
    have harg : -2 * t * 1 * (inner ℂ u v).im = -Real.pi := by
      dsimp only [t]
      have hne : (2 * (inner ℂ u v).im : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [harg, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have hcomm_eq : ψ = (-1 : ℂ) • ψ := by
    have h1 := congrArg (fun T : ChiralFockSpace →L[ℂ] ChiralFockSpace =>
      T (FreeField.CoherentStatesWeyl.expVec 0)) hcomm_AB.eq
    change ((segalUnitaryGroup u).U t).toClm
        (((segalUnitaryGroup v).U 1).toClm (FreeField.CoherentStatesWeyl.expVec 0)) = ψ at h1
    rw [hweyl, hphase] at h1
    exact h1.symm
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hinner : inner ℂ ψ ψ = (1 : ℂ) := by
      dsimp only [ψ]
      rw [((segalUnitaryGroup v).U 1).inner_preserving,
        ((segalUnitaryGroup u).U t).inner_preserving, FreeField.CoherentStatesWeyl.inner_expVec,
        inner_zero_left, Complex.exp_zero]
    rw [h0, inner_zero_left] at hinner
    exact zero_ne_one hinner
  have h2ψ : (2 : ℂ) • ψ = 0 := by
    have hadd : ψ + ψ = 0 := by
      calc ψ + ψ = ψ + (-1 : ℂ) • ψ := by nth_rw 2 [hcomm_eq]
        _ = (1 : ℂ) • ψ + (-1 : ℂ) • ψ := by rw [one_smul]
        _ = ((1 : ℂ) + -1) • ψ := (add_smul 1 (-1) ψ).symm
        _ = 0 := by simp only [add_neg_cancel, zero_smul]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact hadd
  exact hψ_ne ((smul_eq_zero.mp h2ψ).resolve_left (by norm_num))

private theorem chiral_U_neg_eq
    (U_neg : StronglyContUnitaryGroup ChiralFockSpace)
    (hU_neg : IsBorchersTranslation chiralTwoHsmInclusions.toNegInclusion U_neg)
    (s : ℝ) :
    (U_neg.U s).toClm =
      (chiralMobiusFockEquiv (translationSL2R s)).toLinearIsometry.toContinuousLinearMap := by
  let I := chiralTwoHsmInclusions.toNegInclusion
  let clm (M : SL2R) : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
    (chiralMobiusFockEquiv M).toLinearIsometry.toContinuousLinearMap
  obtain ⟨S₀, hSM, hSxi, hSU, _⟩ := halfLine_bisognano_wichmann
  have hM_eq (t : ℝ) : I.modM.D.unitary t = clm (dilationSL2R (-2 * Real.pi * t)) := by
    rw [standardModularData_unitary_eq I.modM S₀ hSM.symm hSxi.symm t]
    ext ψ
    exact hSU t ψ
  have hT_cov :
      conjVonNeumannAlgebra (chiralMobiusFockEquiv (translationSL2R 1)) S₀.M = I.modN.M := by
    rw [hSM]
    have hpole : ∀ y ∈ Ioi (0 : ℝ),
        (translationSL2R 1).val 1 0 * y + (translationSL2R 1).val 1 1 ≠ 0 := by
      intro y _; change 0 * y + 1 ≠ 0; norm_num
    rw [chiralRegionVN_mobius_covariance (translationSL2R 1) (Ioi 0) hpole]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (1 : ℝ) < (1 * y + 1) / (0 * y + 1)
      have hy' : 0 < y := hy
      simp only [one_mul, zero_mul, zero_add, div_one]; linarith
    · intro hx
      have hx' : (1 : ℝ) < x := hx
      refine ⟨x - 1, show (0 : ℝ) < x - 1 by linarith, ?_⟩
      change (1 * (x - 1) + 1) / (0 * (x - 1) + 1) = x
      simp only [one_mul, zero_mul, zero_add, div_one]; ring
  have hN_xi : I.modN.xi = chiralMobiusFockEquiv (translationSL2R 1) S₀.xi := by
    rw [hSxi]; exact (secondQuantization_vacuum _ _).symm
  have hT_inv (a : ℝ) : (translationSL2R a)⁻¹ = translationSL2R (-a) := by
    apply inv_eq_of_mul_eq_one_right
    rw [translationSL2R_mul, add_neg_cancel]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [translationSL2R]
  have hT_symm (a : ℝ) (ψ : ChiralFockSpace) :
      (chiralMobiusFockEquiv (translationSL2R a)).symm ψ =
        chiralMobiusFockEquiv (translationSL2R (-a)) ψ := by
    apply (chiralMobiusFockEquiv (translationSL2R a)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, chiralMobiusFockEquiv_mul, ← hT_inv a,
      mul_inv_cancel, chiralMobiusFockEquiv_one]
  have hlt (r : ℝ) (hr : r < 1) : (U_neg.U r).toClm = clm (translationSL2R r) := by
    let t : ℝ := Real.log (1 - r) / (2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harg : 1 - Real.exp (2 * Real.pi * t) = r := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ h2pi, Real.exp_log (by linarith)]
      ring
    have hcoc := hU_neg.2.2.2.2.2.2.1 t
    rw [harg] at hcoc
    rw [hcoc, standardModularData_unitary_eq_conj S₀ I.modN
      (chiralMobiusFockEquiv (translationSL2R 1)) hT_cov.symm hN_xi (-t), hM_eq t]
    ext ψ
    have hmul_apply (A B : ChiralFockSpace →L[ℂ] ChiralFockSpace) : (A * B) ψ = A (B ψ) := rfl
    have hconj_apply (V : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace)
        (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) (x : ChiralFockSpace) :
        (V.conjStarAlgEquiv A) x = V (A (V.symm x)) := rfl
    have hclm_apply (A : SL2R) (x : ChiralFockSpace) :
        clm A x = chiralMobiusFockEquiv A x := rfl
    rw [hmul_apply, hconj_apply, hclm_apply, hclm_apply, hSU (-t), hT_symm 1,
      chiralMobiusFockEquiv_mul, chiralMobiusFockEquiv_mul, chiralMobiusFockEquiv_mul]
    have hmat : translationSL2R 1 * dilationSL2R (-2 * Real.pi * (-t)) * translationSL2R (-1) *
        dilationSL2R (-2 * Real.pi * t) = translationSL2R r := by
      have hneg : -2 * Real.pi * (-t) = 2 * Real.pi * t := by ring
      have hneg2 : -2 * Real.pi * t = -(2 * Real.pi * t) := by ring
      rw [hneg, hneg2, mul_assoc (translationSL2R 1), mul_assoc (translationSL2R 1),
        dilationSL2R_conj_translationSL2R, translationSL2R_mul]
      exact congrArg translationSL2R (by linarith)
    rw [hmat]
  by_cases hs : s < 1
  · exact hlt s hs
  · have hns : -s < 1 := by linarith
    have h1 := hlt (-s) hns
    have hUinv : (U_neg.U s).toClm * (U_neg.U (-s)).toClm = 1 := by
      change (U_neg.U s).toClm.comp (U_neg.U (-s)).toClm = 1
      rw [← U_neg.map_add, add_neg_cancel, U_neg.map_zero]; rfl
    have hMinv : clm (translationSL2R (-s)) * clm (translationSL2R s) = 1 := by
      ext ψ
      change chiralMobiusFockEquiv (translationSL2R (-s))
        (chiralMobiusFockEquiv (translationSL2R s) ψ) = ψ
      rw [chiralMobiusFockEquiv_mul, ← hT_inv s, inv_mul_cancel, chiralMobiusFockEquiv_one]
    calc (U_neg.U s).toClm
        = (U_neg.U s).toClm * 1 := (mul_one _).symm
      _ = (U_neg.U s).toClm * (clm (translationSL2R (-s)) * clm (translationSL2R s)) := by
            rw [hMinv]
      _ = ((U_neg.U s).toClm * (U_neg.U (-s)).toClm) * clm (translationSL2R s) := by
            rw [← h1, mul_assoc]
      _ = clm (translationSL2R s) := by rw [hUinv, one_mul]

private theorem chiral_U_pos_eq
    (U_pos : StronglyContUnitaryGroup ChiralFockSpace)
    (hU_pos : IsPosBorchersTranslation chiralTwoHsmInclusions.toPosInclusion U_pos)
    (s : ℝ) (M : SL2R) (hM : M.val = !![1, 0; -s, 1]) :
    (U_pos.U s).toClm = (chiralMobiusFockEquiv M).toLinearIsometry.toContinuousLinearMap := by
  let sc (a : ℝ) : SL2R := ⟨!![1, 0; a, 1], by rw [Matrix.det_fin_two]; simp⟩
  have hMeq : M = sc (-s) := Subtype.ext hM
  rw [hMeq]
  let I := chiralTwoHsmInclusions.toPosInclusion
  let clm (A : SL2R) : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
    (chiralMobiusFockEquiv A).toLinearIsometry.toContinuousLinearMap
  have hsc_mul (a b : ℝ) : sc a * sc b = sc (a + b) := by
    apply Subtype.ext
    change (sc a).val * (sc b).val = (sc (a + b)).val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hsc_conj (a b : ℝ) : dilationSL2R a * sc b * dilationSL2R (-a) = sc (Real.exp (-a) * b) := by
    apply Subtype.ext
    change (dilationSL2R a).val * (sc b).val * (dilationSL2R (-a)).val =
      (sc (Real.exp (-a) * b)).val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [dilationSL2R, sc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_neg]
    · rw [← Real.exp_add, show a / 2 + -a / 2 = 0 by ring, Real.exp_zero]
    · rw [mul_right_comm, ← Real.exp_add, show -a / 2 + -a / 2 = -a by ring]
    · rw [← Real.exp_add, show -a / 2 + a / 2 = 0 by ring, Real.exp_zero]
  obtain ⟨S₀, hSM, hSxi, hSU, _⟩ := halfLine_bisognano_wichmann
  have hM_eq (t : ℝ) : I.modM.D.unitary t = clm (dilationSL2R (-2 * Real.pi * t)) := by
    rw [standardModularData_unitary_eq I.modM S₀ hSM.symm hSxi.symm t]
    ext ψ
    exact hSU t ψ
  have hK_cov : conjVonNeumannAlgebra (chiralMobiusFockEquiv (sc 1)) S₀.M = I.modN.M := by
    rw [hSM]
    have hpole : ∀ y ∈ Ioi (0 : ℝ), (sc 1).val 1 0 * y + (sc 1).val 1 1 ≠ 0 := by
      intro y hy; have hy' : 0 < y := hy; change 1 * y + 1 ≠ 0; linarith
    rw [chiralRegionVN_mobius_covariance (sc 1) (Ioi 0) hpole]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : 0 < y := hy
      change 0 < (1 * y + 0) / (1 * y + 1) ∧ (1 * y + 0) / (1 * y + 1) < 1
      simp only [one_mul, add_zero]
      exact ⟨div_pos hy' (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      have hx0' : (0 : ℝ) < x := hx0
      have hx1' : x < 1 := hx1
      refine ⟨x / (1 - x), div_pos hx0' (sub_pos.mpr hx1'), ?_⟩
      change (1 * (x / (1 - x)) + 0) / (1 * (x / (1 - x)) + 1) = x
      have hne : 1 - x ≠ 0 := (sub_pos.mpr hx1').ne'
      field_simp [hne]; ring
  have hN_xi : I.modN.xi = chiralMobiusFockEquiv (sc 1) S₀.xi := by
    rw [hSxi]; exact (secondQuantization_vacuum _ _).symm
  have hK_inv (a : ℝ) : (sc a)⁻¹ = sc (-a) := by
    apply inv_eq_of_mul_eq_one_right
    rw [hsc_mul, add_neg_cancel]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sc]
  have hK_symm (a : ℝ) (ψ : ChiralFockSpace) :
      (chiralMobiusFockEquiv (sc a)).symm ψ = chiralMobiusFockEquiv (sc (-a)) ψ := by
    apply (chiralMobiusFockEquiv (sc a)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, chiralMobiusFockEquiv_mul, ← hK_inv a,
      mul_inv_cancel, chiralMobiusFockEquiv_one]
  have hgt (r : ℝ) (hr : -1 < r) : (U_pos.U r).toClm = clm (sc (-r)) := by
    let t : ℝ := Real.log (1 + r) / (2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harg : Real.exp (2 * Real.pi * t) - 1 = r := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ h2pi, Real.exp_log (by linarith)]
      ring
    have hcoc := hU_pos.2.2.2.2.2.2.1 t
    rw [harg] at hcoc
    rw [hcoc, standardModularData_unitary_eq_conj S₀ I.modN (chiralMobiusFockEquiv (sc 1))
      hK_cov.symm hN_xi t, hM_eq (-t)]
    ext ψ
    have hmul_apply (A B : ChiralFockSpace →L[ℂ] ChiralFockSpace) : (A * B) ψ = A (B ψ) := rfl
    have hconj_apply (V : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace)
        (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) (x : ChiralFockSpace) :
        (V.conjStarAlgEquiv A) x = V (A (V.symm x)) := rfl
    have hclm_apply (A : SL2R) (x : ChiralFockSpace) :
        clm A x = chiralMobiusFockEquiv A x := rfl
    rw [hmul_apply, hconj_apply, hclm_apply, hclm_apply, hSU t, hK_symm 1,
      chiralMobiusFockEquiv_mul, chiralMobiusFockEquiv_mul, chiralMobiusFockEquiv_mul]
    have hmat : sc 1 * dilationSL2R (-2 * Real.pi * t) * sc (-1) *
        dilationSL2R (-2 * Real.pi * (-t)) = sc (-r) := by
      have hneg : -2 * Real.pi * (-t) = -(-2 * Real.pi * t) := by ring
      rw [hneg, mul_assoc (sc 1), mul_assoc (sc 1), hsc_conj, hsc_mul]
      refine congrArg sc ?_
      rw [show -(-2 * Real.pi * t) = 2 * Real.pi * t by ring]
      linarith
    rw [hmat]
  by_cases hs : -1 < s
  · exact hgt s hs
  · have hns : -1 < -s := by linarith
    have h1 := hgt (-s) hns
    rw [neg_neg] at h1
    have hUinv : (U_pos.U s).toClm * (U_pos.U (-s)).toClm = 1 := by
      change (U_pos.U s).toClm.comp (U_pos.U (-s)).toClm = 1
      rw [← U_pos.map_add, add_neg_cancel, U_pos.map_zero]; rfl
    have hMinv : clm (sc s) * clm (sc (-s)) = 1 := by
      ext ψ
      change chiralMobiusFockEquiv (sc s) (chiralMobiusFockEquiv (sc (-s)) ψ) = ψ
      rw [chiralMobiusFockEquiv_mul, ← hK_inv s, mul_inv_cancel, chiralMobiusFockEquiv_one]
    calc (U_pos.U s).toClm
        = (U_pos.U s).toClm * 1 := (mul_one _).symm
      _ = (U_pos.U s).toClm * (clm (sc s) * clm (sc (-s))) := by rw [hMinv]
      _ = ((U_pos.U s).toClm * (U_pos.U (-s)).toClm) * clm (sc (-s)) := by rw [← h1, mul_assoc]
      _ = clm (sc (-s)) := by rw [hUinv, one_mul]

private theorem isBorchersTranslation_congr {I₁ I₂ : HalfSidedModularInclusion H}
    (hM : I₁.M = I₂.M) (hN : I₁.N = I₂.N) (hxi : I₁.xi = I₂.xi)
    {U : StronglyContUnitaryGroup H} (hU : IsBorchersTranslation I₁ U) :
    IsBorchersTranslation I₂ U := by
  have hM_U (t : ℝ) : I₂.modM.D.unitary t = I₁.modM.D.unitary t :=
    standardModularData_unitary_eq I₂.modM I₁.modM hM.symm hxi.symm t
  have hN_U (t : ℝ) : I₂.modN.D.unitary t = I₁.modN.D.unitary t :=
    standardModularData_unitary_eq I₂.modN I₁.modN hN.symm hxi.symm t
  have hM_J (x : H) : I₂.modM.J x = I₁.modM.J x :=
    standardModularData_J_eq I₂.modM I₁.modM hM.symm hxi.symm x
  have hN_J (x : H) : I₂.modN.J x = I₁.modN.J x :=
    standardModularData_J_eq I₂.modN I₁.modN hN.symm hxi.symm x
  rcases hU with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨h1, fun s => by rw [← hxi]; exact h2 s,
    fun t s => by rw [hM_U t, hM_U (-t)]; exact h3 t s,
    fun t s => by rw [hN_U t, hN_U (-t)]; exact h4 t s,
    fun s x => by rw [hM_J, hM_J]; exact h5 s x,
    fun s x => by rw [hN_J, hN_J]; exact h6 s x,
    fun t => by rw [hN_U (-t), hM_U t]; exact h7 t,
    fun t => by rw [hN_U t, hM_U t]; exact h8 t,
    fun x => by rw [hN_J, hM_J]; exact h9 x,
    fun a => by rw [← hN, ← hM]; exact h10 a,
    fun s hs a ha => by rw [← hM] at ha ⊢; exact h11 s hs a ha⟩

private theorem pos_cocycle_one_of_eq (I : PosHalfSidedModularInclusion H)
    (U : StronglyContUnitaryGroup H) (hU : IsPosBorchersTranslation I U)
    (hEq : I.N = I.M) (r : ℝ) (hr : -1 < r) : (U.U r).toClm = 1 := by
  have hUmod (t : ℝ) : I.modN.D.unitary t = I.modM.D.unitary t :=
    standardModularData_unitary_eq I.modN I.modM hEq rfl t
  let t : ℝ := Real.log (1 + r) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : Real.exp (2 * Real.pi * t) - 1 = r := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ h2pi, Real.exp_log (by linarith)]
    ring
  have hcoc := hU.2.2.2.2.2.2.1 t
  rwa [harg, hUmod t, I.modM.D.unitary_mul_neg] at hcoc

private theorem freeScalar_Npos_ne_M
    (U_pos : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos))
    (hU_pos : IsPosBorchersTranslation freeScalarTwoWedgeInclusions.toPosInclusion U_pos) :
    freeScalarTwoWedgeInclusions.N_pos ≠ freeScalarTwoWedgeInclusions.M := by
  intro hEq
  have h1 := pos_cocycle_one_of_eq freeScalarTwoWedgeInclusions.toPosInclusion U_pos hU_pos
    hEq (1 / 2) (by norm_num)
  rw [freeScalar_U_pos_eq U_pos hU_pos (1 / 2)] at h1
  exact poincare_pastNull_half_ne_one h1

private theorem freeScalar_Nneg_ne_Npos :
    freeScalarTwoWedgeInclusions.N_neg ≠ freeScalarTwoWedgeInclusions.N_pos := by
  let P := freeScalarTwoWedgeInclusions
  intro hEq
  apply HalfSidedModularInclusion.not_pos_half_sided_of_isProper
    unitNullWedgeInclusion unitNullWedgeInclusion_nontrivial
  intro t ht a ha
  have ha_pos : a ∈ P.N_pos := hEq ▸ ha
  have hmem' : unitNullWedgeInclusion.modM.sigma t a ∈ P.N_pos := by
    have h := P.half_sided_pos t ht a ha_pos
    rw [standardModularData_sigma_eq _ unitNullWedgeInclusion.modM] at h
    · exact h
    · rfl
    · rfl
  change unitNullWedgeInclusion.modM.sigma t a ∈ P.N_neg
  rwa [hEq]

private theorem freeScalar_poincare_comm_pair (a b : ℝ) :
    poincTrans' ![a, a, 0, 0] * poincTrans' ![b, -b, 0, 0] =
      poincTrans' ![b, -b, 0, 0] * poincTrans' ![a, a, 0, 0] := by
  apply Prod.ext
  · change ![a, a, 0, 0] + lorentzAction (sl2c_to_lorentz 1) ![b, -b, 0, 0] =
      ![b, -b, 0, 0] + lorentzAction (sl2c_to_lorentz 1) ![a, a, 0, 0]
    rw [map_one]
    change ![a, a, 0, 0] + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec ![b, -b, 0, 0] =
      ![b, -b, 0, 0] + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec ![a, a, 0, 0]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp <;> ring
  · rfl

private theorem freeScalar_poincare_decomp_eq (g : Poincare2D) :
    poincTrans' ![(g.t + g.x) / 2, (g.t + g.x) / 2, 0, 0] *
      poincTrans' ![(g.t - g.x) / 2, -((g.t - g.x) / 2), 0, 0] *
      poincBoost' g.rapidity = (![g.t, g.x, 0, 0], xBoost g.rapidity) := by
  apply Prod.ext
  · change (![(g.t + g.x) / 2, (g.t + g.x) / 2, 0, 0] +
        lorentzAction (sl2c_to_lorentz 1)
          ![(g.t - g.x) / 2, -((g.t - g.x) / 2), 0, 0]) +
        lorentzAction (sl2c_to_lorentz (1 * 1)) 0 = ![g.t, g.x, 0, 0]
    rw [one_mul, map_one]
    change (![(g.t + g.x) / 2, (g.t + g.x) / 2, 0, 0] +
        (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
          ![(g.t - g.x) / 2, -((g.t - g.x) / 2), 0, 0]) +
        (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec 0 = ![g.t, g.x, 0, 0]
    rw [Matrix.one_mulVec, Matrix.mulVec_zero, add_zero]
    ext i; fin_cases i <;> simp <;> ring
  · change (1 : SL2C) * 1 * xBoost g.rapidity = xBoost g.rapidity
    rw [one_mul, one_mul]

private theorem freeScalar_witness_part :
    freeScalarTwoWedgeInclusions.N_neg ≠ freeScalarTwoWedgeInclusions.M ∧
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
        (R.rep ⟨0, 0, 1⟩).toClm ≠ 1 := by
  let P := freeScalarTwoWedgeInclusions
  let U_neg := wedgeNullTranslationGroup 1 one_pos 1
  have hU_neg_unit : IsBorchersTranslation unitNullWedgeInclusion U_neg :=
    wedgeNullTranslationGroup_isBorchersTranslation 1 one_pos 1 zero_le_one
  have hU_neg : IsBorchersTranslation P.toNegInclusion U_neg :=
    isBorchersTranslation_congr rfl rfl rfl hU_neg_unit
  obtain ⟨U_pos, hU_pos, hU_pos_uniq⟩ :=
    pos_araki_zsido_half_sided_modular_translation P.toPosInclusion
  have hUn_eq (s : ℝ) : (U_neg.U s).toClm = poincare 1 one_pos (poincTrans' ![s, s, 0, 0]) := by
    change poincare 1 one_pos (poincTrans' (nullRightShift (1 * s))) = _
    rw [one_mul]; rfl
  have hUp_eq (s : ℝ) : (U_pos.U s).toClm = poincare 1 one_pos (poincTrans' ![s, -s, 0, 0]) :=
    freeScalar_U_pos_eq U_pos hU_pos s
  have hcomm : BorchersShiftsCommute P := by
    intro U₁ U₂ hU₁ hU₂ a b
    have heq1 : U₁ = U_neg := borchersTranslation_unique P.toNegInclusion hU₁ hU_neg
    have heq2 : U₂ = U_pos := hU_pos_uniq U₂ hU₂
    rw [heq1, heq2, hUn_eq a, hUp_eq b, poincare_comp_eq, poincare_comp_eq]
    exact congrArg (poincare 1 one_pos) (freeScalar_poincare_comm_pair a b)
  obtain ⟨R, hR_clm⟩ :=
    exists_poincare2DRep P U_neg U_pos hU_neg hU_pos (hcomm U_neg U_pos hU_neg hU_pos)
  have hR_isMod : IsModularPoincare2DRep P U_neg U_pos R :=
    isModularPoincare2DRep_of_formula P U_neg U_pos hU_neg hU_pos
      (hcomm U_neg U_pos hU_neg hU_pos) R hR_clm
  have hR_eq (g : Poincare2D) :
      (R.rep g).toClm = poincare 1 one_pos (![g.t, g.x, 0, 0], xBoost g.rapidity) := by
    rw [hR_clm g, hUn_eq, hUp_eq]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hbw : P.modM.D.unitary (-g.rapidity / (2 * Real.pi)) =
        poincare 1 one_pos (poincBoost' g.rapidity) := by
      rw [standardModularData_unitary_eq P.modM (wedgeStandardModularData 1 one_pos) rfl rfl]
      ext ψ
      rw [bisognano_wichmann_modular_flow 1 one_pos (-g.rapidity / (2 * Real.pi)) ψ]
      have harg : -2 * Real.pi * (-g.rapidity / (2 * Real.pi)) = g.rapidity := by
        field_simp [h2pi]
      rw [harg]
      rfl
    rw [hbw, poincare_comp_eq, poincare_comp_eq]
    exact congrArg (poincare 1 one_pos) (freeScalar_poincare_decomp_eq g)
  have hR11 : (R.rep ⟨1, 1, 0⟩).toClm ≠ 1 := by
    rw [hR_isMod.2.2.2.2.1 1]
    exact borchersTranslation_nontrivial_of_isProper unitNullWedgeInclusion
      unitNullWedgeInclusion_nontrivial hU_neg_unit one_ne_zero
  have hRee : (R.rep ⟨Real.exp 1 - 1, Real.exp 1 - 1, 0⟩).toClm ≠ 1 := by
    rw [hR_isMod.2.2.2.2.1 (Real.exp 1 - 1)]
    have hne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne'
    exact borchersTranslation_nontrivial_of_isProper unitNullWedgeInclusion
      unitNullWedgeInclusion_nontrivial hU_neg_unit hne
  obtain ⟨hnt_t, hnt_x, hnt_b⟩ := poincare2DRep_nontrivial_of_negShift R hR11 hRee
  exact ⟨unitNullWedgeInclusion_nontrivial, freeScalar_Npos_ne_M U_pos hU_pos,
    freeScalar_Nneg_ne_Npos, hcomm, R, U_neg, U_pos, hR_isMod, hR_eq, hnt_t, hnt_x, hnt_b⟩

private theorem chiral_noncommuting_control_part :
    chiralTwoHsmInclusions.N_neg ≠ chiralTwoHsmInclusions.M ∧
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
        IsModularPoincare2DRep chiralTwoHsmInclusions U_neg U_pos R := by
  let Q := chiralTwoHsmInclusions
  have hdisj_01_1 : Disjoint (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2 h2
  have hNneg_ne_M : Q.N_neg ≠ Q.M := by
    intro hEq
    have hle : chiralRegionVN (Ioo (0 : ℝ) 1) ≤ chiralRegionVN (Ioi (1 : ℝ)) := by
      rw [show chiralRegionVN (Ioi (1 : ℝ)) = chiralRegionVN (Ioi (0 : ℝ)) from hEq]
      exact chiralRegionVN_isotony Set.Ioo_subset_Ioi_self
    exact chiralRegionVN_not_le_of_disjoint_open isOpen_Ioo ⟨1 / 2, by norm_num⟩ hdisj_01_1 hle
  have hNpos_ne_M : Q.N_pos ≠ Q.M := by
    intro hEq
    have hle : chiralRegionVN (Ioi (1 : ℝ)) ≤ chiralRegionVN (Ioo (0 : ℝ) 1) := by
      rw [show chiralRegionVN (Ioo (0 : ℝ) 1) = chiralRegionVN (Ioi (0 : ℝ)) from hEq]
      exact chiralRegionVN_isotony (Set.Ioi_subset_Ioi zero_le_one)
    exact chiralRegionVN_not_le_of_disjoint_open isOpen_Ioi ⟨2, by norm_num⟩
      hdisj_01_1.symm hle
  have hNneg_ne_Npos : Q.N_neg ≠ Q.N_pos := by
    intro hEq
    exact chiralRegionVN_not_le_of_disjoint_open isOpen_Ioi ⟨2, by norm_num⟩
      hdisj_01_1.symm (le_of_eq hEq)
  obtain ⟨U_neg, hU_neg, hU_neg_uniq⟩ :=
    araki_zsido_half_sided_modular_translation Q.toNegInclusion
  obtain ⟨U_pos, hU_pos, hU_pos_uniq⟩ :=
    pos_araki_zsido_half_sided_modular_translation Q.toPosInclusion
  have hnoncomm :
      (U_neg.U 1).toClm * (U_pos.U (-1)).toClm ≠
        (U_pos.U (-1)).toClm * (U_neg.U 1).toClm := by
    intro hcomm_eq
    let sc1 : SL2R := ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
    have hsc1_val : sc1.val = !![1, 0; -(-1 : ℝ), 1] := by
      simp only [sc1, neg_neg]
    rw [chiral_U_neg_eq U_neg hU_neg 1, chiral_U_pos_eq U_pos hU_pos (-1) sc1 hsc1_val] at hcomm_eq
    let M₁ : SL2R := translationSL2R 1 * sc1
    let M₂ : SL2R := sc1 * translationSL2R 1
    have hEquiv : chiralMobiusFockEquiv M₁ = chiralMobiusFockEquiv M₂ := by
      ext ψ
      have h := congrArg (fun T : ChiralFockSpace →L[ℂ] ChiralFockSpace => T ψ) hcomm_eq
      change chiralMobiusFockEquiv (translationSL2R 1) (chiralMobiusFockEquiv sc1 ψ) =
        chiralMobiusFockEquiv sc1 (chiralMobiusFockEquiv (translationSL2R 1) ψ) at h
      rwa [chiralMobiusFockEquiv_mul, chiralMobiusFockEquiv_mul] at h
    have hVN_eq : conjVonNeumannAlgebra (chiralMobiusFockEquiv M₁) (chiralRegionVN (Ioi 0)) =
        conjVonNeumannAlgebra (chiralMobiusFockEquiv M₂) (chiralRegionVN (Ioi 0)) := by
      rw [hEquiv]
    have h1_00 : M₁.val 0 0 = 2 := by
      change ((translationSL2R 1).val * sc1.val) 0 0 = 2
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h1_01 : M₁.val 0 1 = 1 := by
      change ((translationSL2R 1).val * sc1.val) 0 1 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h1_10 : M₁.val 1 0 = 1 := by
      change ((translationSL2R 1).val * sc1.val) 1 0 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h1_11 : M₁.val 1 1 = 1 := by
      change ((translationSL2R 1).val * sc1.val) 1 1 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2_00 : M₂.val 0 0 = 1 := by
      change (sc1.val * (translationSL2R 1).val) 0 0 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2_01 : M₂.val 0 1 = 1 := by
      change (sc1.val * (translationSL2R 1).val) 0 1 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2_10 : M₂.val 1 0 = 1 := by
      change (sc1.val * (translationSL2R 1).val) 1 0 = 1
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2_11 : M₂.val 1 1 = 2 := by
      change (sc1.val * (translationSL2R 1).val) 1 1 = 2
      simp only [translationSL2R, sc1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hpole₁ : ∀ y ∈ Ioi (0 : ℝ), M₁.val 1 0 * y + M₁.val 1 1 ≠ 0 := by
      intro y hy; have hy' : 0 < y := hy; rw [h1_10, h1_11]; linarith
    have hpole₂ : ∀ y ∈ Ioi (0 : ℝ), M₂.val 1 0 * y + M₂.val 1 1 ≠ 0 := by
      intro y hy; have hy' : 0 < y := hy; rw [h2_10, h2_11]; linarith
    rw [chiralRegionVN_mobius_covariance M₁ (Ioi 0) hpole₁,
      chiralRegionVN_mobius_covariance M₂ (Ioi 0) hpole₂] at hVN_eq
    have himg₁ : mobiusReal M₁ '' Ioi (0 : ℝ) = Ioo (1 : ℝ) 2 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : 0 < y := hy
        unfold mobiusReal
        rw [h1_00, h1_01, h1_10, h1_11, one_mul]
        exact ⟨(one_lt_div (by linarith)).mpr (by linarith),
          (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
      · rintro ⟨hx1, hx2⟩
        have hx1' : (1 : ℝ) < x := hx1
        have hx2' : x < 2 := hx2
        refine ⟨(x - 1) / (2 - x), div_pos (sub_pos.mpr hx1') (sub_pos.mpr hx2'), ?_⟩
        unfold mobiusReal
        rw [h1_00, h1_01, h1_10, h1_11, one_mul]
        have hne : 2 - x ≠ 0 := (sub_pos.mpr hx2').ne'
        field_simp [hne]; ring
    have himg₂ : mobiusReal M₂ '' Ioi (0 : ℝ) = Ioo (1 / 2 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : 0 < y := hy
        unfold mobiusReal
        rw [h2_00, h2_01, h2_10, h2_11, one_mul]
        exact ⟨(div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩
      · rintro ⟨hx1, hx2⟩
        have hx1' : (1 / 2 : ℝ) < x := hx1
        have hx2' : x < 1 := hx2
        have hnum : (0 : ℝ) < 2 * x - 1 := by linarith
        refine ⟨(2 * x - 1) / (1 - x), div_pos hnum (sub_pos.mpr hx2'), ?_⟩
        unfold mobiusReal
        rw [h2_00, h2_01, h2_10, h2_11, one_mul]
        have hne : 1 - x ≠ 0 := (sub_pos.mpr hx2').ne'
        field_simp [hne]; ring
    rw [himg₁, himg₂] at hVN_eq
    have hdisj : Disjoint (Ioo (1 : ℝ) 2) (Ioo (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.1 h2.2
    exact chiralRegionVN_not_le_of_disjoint_open isOpen_Ioo ⟨3 / 2, by norm_num⟩ hdisj
      (le_of_eq hVN_eq)
  have hnot_comm : ¬ BorchersShiftsCommute Q := fun hc =>
    hnoncomm (hc U_neg U_pos hU_neg hU_pos 1 (-1))
  have hno_rep : ¬ ∃ (R : Poincare2DRep ChiralFockSpace)
      (U_neg' U_pos' : StronglyContUnitaryGroup ChiralFockSpace),
      IsModularPoincare2DRep Q U_neg' U_pos' R := by
    rintro ⟨R, U_neg', U_pos', hR⟩
    have heq1 : U_neg' = U_neg := hU_neg_uniq U_neg' hR.1
    have heq2 : U_pos' = U_pos := hU_pos_uniq U_pos' hR.2.1
    have h1 : (U_neg.U 1).toClm = (R.rep ⟨1, 1, 0⟩).toClm := by
      rw [← heq1]; exact (hR.2.2.2.2.1 1).symm
    have h2 : (U_pos.U (-1)).toClm = (R.rep ⟨-1, 1, 0⟩).toClm := by
      rw [← heq2]
      simpa only [neg_neg] using (hR.2.2.2.2.2.1 (-1)).symm
    have hmul_comm : (⟨1, 1, 0⟩ : Poincare2D) * ⟨-1, 1, 0⟩ =
        (⟨-1, 1, 0⟩ : Poincare2D) * ⟨1, 1, 0⟩ := by
      apply poincare2D_ext
      · change 1 + (boost2D 0 (-1, 1)).1 = -1 + (boost2D 0 (1, 1)).1
        rw [boost2D_zero, boost2D_zero]; ring
      · change 1 + (boost2D 0 (-1, 1)).2 = 1 + (boost2D 0 (1, 1)).2
        rw [boost2D_zero, boost2D_zero]
      · change (0 : ℝ) + 0 = 0 + 0; ring
    apply hnoncomm
    rw [h1, h2, ← R.map_mul, hmul_comm, R.map_mul]
  exact ⟨hNneg_ne_M, hNpos_ne_M, hNneg_ne_Npos, hnot_comm,
    ⟨U_neg, U_pos, hU_neg, hU_pos, hnoncomm⟩, hno_rep⟩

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
        IsModularPoincare2DRep chiralTwoHsmInclusions U_neg U_pos R) :=
  ⟨freeScalar_witness_part, chiral_noncommuting_control_part⟩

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

assert_no_sorry two_halfSided_modular_inclusions_poincare2D
assert_no_sorry poincare2D_hsm_witness_and_noncommuting_control

assert_pure_kernel two_halfSided_modular_inclusions_poincare2D
assert_pure_kernel poincare2D_hsm_witness_and_noncommuting_control

assert_statement_coupled two_halfSided_modular_inclusions_poincare2D
  [TwoHalfSidedModularInclusions, BorchersShiftsCommute, Poincare2DRep, IsModularPoincare2DRep]
assert_statement_coupled poincare2D_hsm_witness_and_noncommuting_control
  [freeScalarTwoWedgeInclusions, chiralTwoHsmInclusions, BorchersShiftsCommute, Poincare2DRep,
    IsModularPoincare2DRep]

end

end PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D
