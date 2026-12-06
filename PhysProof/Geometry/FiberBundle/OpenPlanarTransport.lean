import PhysProof.Geometry.FiberBundle.SmoothPlanarConnection

/-! Transport on genuinely open planar chart domains — Coefficients and frames need only be smooth on their stated open domain. -/

noncomputable section
open Set
open scoped NNReal

namespace PhysProof.UnitaryBundleLift

structure IntervalPath (a b : ℝ) where
  pos : ℝ → ℝ × ℝ
  vel : ℝ → ℝ × ℝ
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt pos (vel t) (Icc a b) t
  cont_vel : ContinuousOn vel (Icc a b)

namespace IntervalPath
variable {a b c d : ℝ}

theorem continuousOn (γ : IntervalPath a b) : ContinuousOn γ.pos (Icc a b) :=
  HasDerivWithinAt.continuousOn γ.deriv

def restrict (γ : IntervalPath a b) (h : Icc c d ⊆ Icc a b) : IntervalPath c d where
  pos := γ.pos
  vel := γ.vel
  deriv := fun t ht => (γ.deriv t (h ht)).mono h
  cont_vel := γ.cont_vel.mono h

def ofC1Path {T : ℝ} (γ : C1PathOn T) : IntervalPath 0 T where
  pos := fun t => (γ.x t, γ.y t)
  vel := fun t => (γ.vx t, γ.vy t)
  deriv := fun _ ht => γ.hasDerivWithinAt ht
  cont_vel := γ.cont_vx.prodMk γ.cont_vy

theorem reverseTime_mapsTo (a b : ℝ) : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := by
  intro t ht
  constructor <;> linarith [ht.1, ht.2]

def reverse (γ : IntervalPath a b) : IntervalPath a b where
  pos := fun t => γ.pos (a + b - t)
  vel := fun t => -γ.vel (a + b - t)
  deriv := fun t ht => by
    have h := (γ.deriv _ (reverseTime_mapsTo a b ht)).scomp t
      ((hasDerivWithinAt_id t (Icc a b)).const_sub (a + b)) (reverseTime_mapsTo a b)
    simp only [Function.comp_apply, neg_one_smul] at h
    convert h using 1 <;> rfl
  cont_vel := (γ.cont_vel.comp (continuous_const.sub continuous_id).continuousOn
    (reverseTime_mapsTo a b)).neg

@[simp] theorem reverse_pos_start (γ : IntervalPath a b) : γ.reverse.pos a = γ.pos b := by
  simp [reverse]

@[simp] theorem reverse_pos_end (γ : IntervalPath a b) : γ.reverse.pos b = γ.pos a := by
  simp [reverse]

@[simp] theorem reverse_reverse (γ : IntervalPath a b) : γ.reverse.reverse = γ := by
  have ht (t : ℝ) : a + b - (a + b - t) = t := by ring
  cases γ
  simp only [reverse, ht, neg_neg]

example : (ofC1Path (C1PathOn.parabola 1)).reverse.vel (1 / 2) = (-1, -1) := by
  norm_num [reverse, ofC1Path, C1PathOn.parabola]

assert_pure_kernel reverse
assert_pure_kernel reverse_reverse
end IntervalPath

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

structure OpenPlanarConnection (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [StarRing 𝔸] where
  domain : Set (ℝ × ℝ)
  isOpen_domain : IsOpen domain
  form : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] 𝔸
  smooth : ContDiffOn ℝ ⊤ form domain
  anti : ∀ x ∈ domain, ∀ v, star (form x v) = -form x v

namespace OpenPlanarConnection
variable {a b c d : ℝ}

def along (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b) (t : ℝ) : 𝔸 :=
  P.form (γ.pos t) (γ.vel t)

def Contains (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b) : Prop :=
  MapsTo γ.pos (Icc a b) P.domain

def Horizontal (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b) (g : ℝ → 𝔸) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt g (-(P.along γ t * g t)) (Icc a b) t

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Contains.reverse {P : OpenPlanarConnection 𝔸} {γ : IntervalPath a b}
    (h : P.Contains γ) : P.Contains γ.reverse :=
  fun _ ht => h (IntervalPath.reverseTime_mapsTo a b ht)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
@[simp] theorem along_reverse (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b) (t : ℝ) :
    P.along γ.reverse t = -P.along γ (a + b - t) := by
  simp only [along, IntervalPath.reverse, map_neg]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Horizontal.reverse {P : OpenPlanarConnection 𝔸} {γ : IntervalPath a b}
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) :
    P.Horizontal γ.reverse (fun t => g (a + b - t)) := by
  intro t ht
  have h := (hg _ (IntervalPath.reverseTime_mapsTo a b ht)).scomp t
    ((hasDerivWithinAt_id t (Icc a b)).const_sub (a + b))
    (IntervalPath.reverseTime_mapsTo a b)
  simp only [Function.comp_apply, neg_one_smul, neg_neg] at h
  simp only [along_reverse, neg_mul, neg_neg]
  convert h using 1 <;> rfl

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem along_continuousOn (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (h : P.Contains γ) : ContinuousOn (P.along γ) (Icc a b) :=
  (P.smooth.continuousOn.comp γ.continuousOn h).clm_apply γ.cont_vel

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem along_bounded (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (h : P.Contains γ) : ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ‖P.along γ t‖₊ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.along_continuousOn γ h)
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun t ht => ?_⟩
  exact_mod_cast (hC t ht).trans (le_max_left C 0)

theorem exists_horizontal [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    ∃ g : ℝ → 𝔸, g a = (z : 𝔸) ∧ P.Horizontal γ g ∧
      ∀ t ∈ Icc a b, g t ∈ unitary 𝔸 := by
  obtain ⟨C, hC⟩ := P.along_bounded γ h
  obtain ⟨g, hg0, hgd⟩ := exists_horizontalLift_Icc_of_linear (E := 𝔸)
    (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (P.along γ t)) hab C
    (fun t ht => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 _).trans
      (by exact_mod_cast hC t ht))
    (fun x => by
      convert ((P.along_continuousOn γ h).mul
        (continuousOn_const : ContinuousOn (fun _ : ℝ => x) (Icc a b))).neg using 1 <;> rfl)
    (z : 𝔸)
  have hg : P.Horizontal γ g := fun t ht => by
    simpa only [ContinuousLinearMap.mul_apply'] using hgd t ht
  exact ⟨g, hg0, hg, matrixLift_mem_unitary_Icc _ g C hC
    (fun t ht => P.anti _ (h ht) _) hg (by rw [hg0]; exact z.2)⟩

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem horizontal_unique (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (h : P.Contains γ) {g k : ℝ → 𝔸} (hg : P.Horizontal γ g)
    (hk : P.Horizontal γ k) (h0 : g a = k a) : EqOn g k (Icc a b) := by
  obtain ⟨C, hC⟩ := P.along_bounded γ h
  exact horizontalLift_Icc_unique_of_linear
    (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (P.along γ t)) C
    (fun t ht => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 _).trans
      (by exact_mod_cast hC t (Ico_subset_Icc_self ht))) hg hk h0

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Horizontal.restrict {P : OpenPlanarConnection 𝔸} {γ : IntervalPath a b}
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) (h : Icc c d ⊆ Icc a b) :
    P.Horizontal (γ.restrict h) g := fun t ht => (hg t (h ht)).mono h

def lift [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) : ℝ → 𝔸 :=
  (P.exists_horizontal γ hab h z).choose

theorem lift_spec [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.lift γ hab h z a = (z : 𝔸) ∧ P.Horizontal γ (P.lift γ hab h z) ∧
      ∀ t ∈ Icc a b, P.lift γ hab h z t ∈ unitary 𝔸 :=
  (P.exists_horizontal γ hab h z).choose_spec

def transport [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) : unitary 𝔸 :=
  ⟨P.lift γ hab h z b, (P.lift_spec γ hab h z).2.2 b ⟨hab, le_rfl⟩⟩

theorem transport_eq [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸) (γ : IntervalPath a b)
    (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) {g : ℝ → 𝔸}
    (hg : P.Horizontal γ g) (h0 : g a = (z : 𝔸)) :
    (P.transport γ hab h z : 𝔸) = g b :=
  P.horizontal_unique γ h (P.lift_spec γ hab h z).2.1 hg
    ((P.lift_spec γ hab h z).1.trans h0.symm) ⟨hab, le_rfl⟩

theorem transport_refl [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a a) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ le_rfl h z = z :=
  Subtype.ext (P.lift_spec γ le_rfl h z).1

theorem transport_reverse_transport [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ.reverse hab h.reverse (P.transport γ hab h z) = z := by
  apply Subtype.ext
  have hg := P.lift_spec γ hab h z
  have heq := P.transport_eq γ.reverse hab h.reverse (P.transport γ hab h z)
    hg.2.1.reverse (by simp [transport])
  simpa only [add_sub_cancel_right] using heq.trans (by simpa using hg.1)

theorem transport_transport_reverse [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ hab h (P.transport γ.reverse hab h.reverse z) = z := by
  simpa only [IntervalPath.reverse_reverse] using
    P.transport_reverse_transport γ.reverse hab h.reverse z

def transportEquiv [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a b) (hab : a ≤ b) (h : P.Contains γ) : unitary 𝔸 ≃ unitary 𝔸 where
  toFun := P.transport γ hab h
  invFun := P.transport γ.reverse hab h.reverse
  left_inv := P.transport_reverse_transport γ hab h
  right_inv := P.transport_transport_reverse γ hab h

theorem transport_split [CompleteSpace 𝔸] (P : OpenPlanarConnection 𝔸)
    (γ : IntervalPath a b) (h : P.Contains γ) (hac : a ≤ c) (hcb : c ≤ b)
    (z : unitary 𝔸) :
    P.transport (γ.restrict (Icc_subset_Icc hac le_rfl)) hcb
      (fun _ ht => h ((Icc_subset_Icc hac le_rfl) ht))
      (P.transport (γ.restrict (Icc_subset_Icc le_rfl hcb)) hac
        (fun _ ht => h ((Icc_subset_Icc le_rfl hcb) ht)) z) =
      P.transport γ (hac.trans hcb) h z := by
  let g := P.lift γ (hac.trans hcb) h z
  have hg := P.lift_spec γ (hac.trans hcb) h z
  have hleft := P.transport_eq (γ.restrict (Icc_subset_Icc le_rfl hcb)) hac
    (fun _ ht => h ((Icc_subset_Icc le_rfl hcb) ht)) z
    (hg.2.1.restrict (Icc_subset_Icc le_rfl hcb)) hg.1
  apply Subtype.ext
  exact P.transport_eq (γ.restrict (Icc_subset_Icc hac le_rfl)) hcb
    (fun _ ht => h ((Icc_subset_Icc hac le_rfl) ht)) _
    (hg.2.1.restrict (Icc_subset_Icc hac le_rfl)) hleft.symm

assert_pure_kernel exists_horizontal
assert_pure_kernel horizontal_unique
assert_pure_kernel transport_split
assert_pure_kernel Horizontal.reverse
assert_pure_kernel transport_reverse_transport
assert_pure_kernel transport_transport_reverse
assert_pure_kernel transportEquiv
end OpenPlanarConnection
end PhysProof.UnitaryBundleLift
