import PhysProof.Geometry.FiberBundle.NormedAtlasHolonomy
import PhysProof.Geometry.FiberBundle.MatrixHorizontalLift

/-! Normed Atlas Legacy Shape — Existence and uniqueness of horizontal lifts for normed atlases. The two claims in `Connection.lean` contradict each other: their velocity ignores the connection, so horizontal means zero velocity. -/

noncomputable section
open Set

namespace PhysProof.UnitaryBundleLift

namespace NormedTransportAtlas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [CompleteSpace 𝔸]
  {F : E → Type*} {ι : Type*}

def CoversBase (B : NormedTransportAtlas E 𝔸 F ι) : Prop :=
  ∀ x : E, ∃ i, x ∈ (B.connection i).domain

theorem horizontal_exists_of_start (B : NormedTransportAtlas E 𝔸 F ι) (hB : B.CoversBase)
    {a b : ℝ} (hab : a ≤ b) (γ : BaseIntervalPath E a b) (z : F (γ.pos a)) :
    ∃ f : (t : Icc a b) → F (γ.pos t), B.IsHorizontal γ f ∧ f ⟨a, le_rfl, hab⟩ = z :=
  (B.existsUnique_horizontal γ hab (fun t _ => hB (γ.pos t)) z).exists

theorem horizontal_eq_of_start (B : NormedTransportAtlas E 𝔸 F ι) (hB : B.CoversBase)
    {a b : ℝ} (hab : a ≤ b) (γ : BaseIntervalPath E a b)
    {f₁ f₂ : (t : Icc a b) → F (γ.pos t)}
    (h₁ : B.IsHorizontal γ f₁) (h₂ : B.IsHorizontal γ f₂)
    (h0 : f₁ ⟨a, le_rfl, hab⟩ = f₂ ⟨a, le_rfl, hab⟩) : ∀ t, f₁ t = f₂ t :=
  congrFun ((B.existsUnique_horizontal γ hab (fun t _ => hB (γ.pos t)) _).unique
    ⟨h₁, rfl⟩ ⟨h₂, h0.symm⟩)

theorem horizontal_exists_of_start_unit (B : NormedTransportAtlas E 𝔸 F ι)
    (hB : B.CoversBase) (γ : BaseIntervalPath E 0 1) (z : F (γ.pos 0)) :
    ∃ f : (t : Icc (0 : ℝ) 1) → F (γ.pos t),
      B.IsHorizontal γ f ∧ f ⟨0, le_rfl, zero_le_one⟩ = z :=
  B.horizontal_exists_of_start hB zero_le_one γ z

theorem horizontal_eq_of_start_unit (B : NormedTransportAtlas E 𝔸 F ι)
    (hB : B.CoversBase) (γ : BaseIntervalPath E 0 1)
    {f₁ f₂ : (t : Icc (0 : ℝ) 1) → F (γ.pos t)}
    (h₁ : B.IsHorizontal γ f₁) (h₂ : B.IsHorizontal γ f₂)
    (h0 : f₁ ⟨0, le_rfl, zero_le_one⟩ = f₂ ⟨0, le_rfl, zero_le_one⟩) : ∀ t, f₁ t = f₂ t :=
  B.horizontal_eq_of_start hB zero_le_one γ h₁ h₂ h0

theorem horizontal_const_of_const (B : NormedTransportAtlas E 𝔸 F ι) (hB : B.CoversBase)
    (x : E) {a b : ℝ} (hab : a ≤ b)
    {f : (t : Icc a b) → F ((BaseIntervalPath.const x a b).pos t)}
    (hf : B.IsHorizontal (BaseIntervalPath.const x a b) f) : ∀ t, f t = f ⟨a, le_rfl, hab⟩ :=
  B.horizontal_eq_of_start hB hab (BaseIntervalPath.const x a b) hf
    (B.isHorizontal_const x (f ⟨a, le_rfl, hab⟩)) rfl

theorem gluedLift_const (B : NormedTransportAtlas E 𝔸 F ι) (x : E) {a b : ℝ}
    (q : B.Itinerary (BaseIntervalPath.const x a b) a b) (z : F x) (t : Icc a b) :
    B.gluedLift (BaseIntervalPath.const x a b) q z t = z :=
  (congrFun (B.horizontal_unique (BaseIntervalPath.const x a b) q z (f := fun _ => z)
    (B.isHorizontal_const x z) rfl) t).symm

theorem horizontal_const_of_mem_chart (B : NormedTransportAtlas E 𝔸 F ι)
    (x : E) (hx : ∃ i, x ∈ (B.connection i).domain) {a b : ℝ} (hab : a ≤ b)
    {f : (t : Icc a b) → F ((BaseIntervalPath.const x a b).pos t)}
    (hf : B.IsHorizontal (BaseIntervalPath.const x a b) f) :
    ∀ t, f t = f ⟨a, le_rfl, hab⟩ := by
  let q := Classical.choice (B.exists_itinerary (BaseIntervalPath.const x a b) hab
    (fun _ _ => hx))
  have h := B.horizontal_unique (BaseIntervalPath.const x a b) q (f ⟨a, le_rfl, hab⟩) hf rfl
  intro t
  rw [h]
  exact (B.gluedLift_const x q _ t).trans (B.gluedLift_const x q _ _).symm

theorem itinerary_eval_const (B : NormedTransportAtlas E 𝔸 F ι) (x : E) {a b : ℝ}
    (q : B.Itinerary (BaseIntervalPath.const x a b) a b) (z : F x) : q.eval z = z :=
  (B.gluedLift_final (BaseIntervalPath.const x a b) q z).symm.trans (B.gluedLift_const x q z _)

end NormedTransportAtlas

namespace AtlasLegacyShapeExample
open NormedTransportAtlas

theorem fourDim_coversBase : FourDimAtlasExample.atlas.CoversBase := by
  intro x
  by_cases h : x 0 < 3 / 4
  · exact ⟨false, h⟩
  · exact ⟨true, by change (1 : ℝ) / 4 < x 0; push Not at h; linarith⟩

example (f₁ f₂ : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ))
    (h₁ : FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f₁)
    (h₂ : FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f₂)
    (h0 : f₁ ⟨0, le_rfl, zero_le_one⟩ = f₂ ⟨0, le_rfl, zero_le_one⟩) : f₁ = f₂ :=
  funext (FourDimAtlasExample.atlas.horizontal_eq_of_start_unit fourDim_coversBase _ h₁ h₂ h0)

example (z : unitary (Quaternion ℝ)) :
    ∃ f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f ∧
        f ⟨0, le_rfl, zero_le_one⟩ = z :=
  FourDimAtlasExample.atlas.horizontal_exists_of_start_unit fourDim_coversBase _ z

theorem unitary_ne_neg (u : unitary (Quaternion ℝ)) : u ≠ -u := by
  intro h
  have h1 : ((u : Quaternion ℝ)) = -(u : Quaternion ℝ) := congrArg Subtype.val h
  have h2 : (u : Quaternion ℝ) = 0 := by
    have : (2 : ℝ) • (u : Quaternion ℝ) = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; simp
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h3 := Unitary.star_mul_self_of_mem u.2
  rw [h2, mul_zero] at h3
  exact zero_ne_one h3

def flipAtOne (f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ)) :
    (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ) :=
  fun t => if (t : ℝ) = 1 then -(f t) else f t

theorem flipped_not_horizontal {f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ)}
    (hf : FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f) :
    ¬ FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path (flipAtOne f) := by
  intro hflip
  have h0 : f ⟨0, le_rfl, zero_le_one⟩ = flipAtOne f ⟨0, le_rfl, zero_le_one⟩ := by
    simp [flipAtOne]
  have h := FourDimAtlasExample.atlas.horizontal_eq_of_start fourDim_coversBase zero_le_one
    NormedBaseExample.path (f₁ := f) (f₂ := flipAtOne f) hf hflip h0 ⟨1, zero_le_one, le_rfl⟩
  have h1 : flipAtOne f ⟨1, zero_le_one, le_rfl⟩ = -(f ⟨1, zero_le_one, le_rfl⟩) := by
    simp [flipAtOne]
  rw [h1] at h
  exact unitary_ne_neg _ h

theorem flipped_control_inhabited (z : unitary (Quaternion ℝ)) :
    ∃ f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f ∧
      f ⟨0, le_rfl, zero_le_one⟩ = z ∧
      ¬ FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path (flipAtOne f) := by
  obtain ⟨f, hf, h0⟩ := (FourDimAtlasExample.unique_lift z).exists
  exact ⟨f, hf, h0, flipped_not_horizontal hf⟩

def emptyAtlas : NormedTransportAtlas NormedBaseExample.Base (Quaternion ℝ)
    (fun _ => unitary (Quaternion ℝ)) Unit :=
  .ofFrames NormedBaseExample.connection rfl (fun _ => BaseUnitaryFrame.identity)
    (fun _ => ∅) (fun _ => isOpen_empty)

theorem emptyAtlas_horizontal {a b : ℝ} (γ : BaseIntervalPath NormedBaseExample.Base a b)
    (f : (t : Icc a b) → unitary (Quaternion ℝ)) : emptyAtlas.IsHorizontal γ f := by
  intro c d p
  exact absurd (p.contains c ⟨le_rfl, p.ordered⟩) (notMem_empty _)

def jump : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ) :=
  fun t => if (t : ℝ) = 0 then 1 else -1

theorem jump_zero : jump ⟨0, le_rfl, zero_le_one⟩ = 1 := by simp [jump]

theorem jump_one : jump ⟨1, zero_le_one, le_rfl⟩ = -1 := by simp [jump]

theorem one_ne_neg_one : (1 : unitary (Quaternion ℝ)) ≠ -1 := by
  simpa using unitary_ne_neg 1

theorem uniqueness_fails_without_cover :
    ¬ ∀ f₁ f₂ : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      emptyAtlas.IsHorizontal NormedBaseExample.path f₁ →
      emptyAtlas.IsHorizontal NormedBaseExample.path f₂ →
      f₁ ⟨0, le_rfl, zero_le_one⟩ = f₂ ⟨0, le_rfl, zero_le_one⟩ → f₁ = f₂ := by
  intro h
  have hor₁ : emptyAtlas.IsHorizontal NormedBaseExample.path
      (fun _ => (1 : unitary (Quaternion ℝ))) := by
    intro c d p
    exact emptyAtlas_horizontal NormedBaseExample.path (fun _ => 1) p
  have hor₂ : emptyAtlas.IsHorizontal NormedBaseExample.path jump := by
    intro c d p
    exact emptyAtlas_horizontal NormedBaseExample.path jump p
  have heq := h (fun _ => 1) jump hor₁ hor₂ jump_zero.symm
  have h1 := congrFun heq ⟨1, zero_le_one, le_rfl⟩
  rw [jump_one] at h1
  exact one_ne_neg_one h1

theorem const_fails_without_chart :
    ¬ ∀ f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      emptyAtlas.IsHorizontal (BaseIntervalPath.const (0 : NormedBaseExample.Base) 0 1) f →
      ∀ t, f t = f ⟨0, le_rfl, zero_le_one⟩ := by
  intro h
  have h1 := h jump (emptyAtlas_horizontal _ _) ⟨1, zero_le_one, le_rfl⟩
  rw [jump_one, jump_zero] at h1
  exact one_ne_neg_one h1.symm

theorem along_one_imI :
    (NormedBaseExample.connection.along NormedBaseExample.path 1).imI = 8 := by
  simp [OpenBaseConnection.along, NormedBaseExample.connection, NormedBaseExample.path,
    NormedBaseExample.fourForm_apply, Fin.sum_univ_four, NormedBaseExample.generator,
    quatI, quatJ]
  norm_num

theorem const_not_horizontal (z : unitary (Quaternion ℝ)) :
    ¬ NormedBaseExample.connection.Horizontal NormedBaseExample.path
      (fun _ => (z : Quaternion ℝ)) := by
  intro h
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  have h2 : HasDerivWithinAt (fun _ : ℝ => (z : Quaternion ℝ)) 0 (Icc (0 : ℝ) 1) 1 :=
    hasDerivWithinAt_const _ _ _
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
  have he := hu.eq_deriv _ h1 h2
  have hAz : NormedBaseExample.connection.along NormedBaseExample.path 1 * (z : Quaternion ℝ)
      = 0 := neg_eq_zero.mp he
  have hA : NormedBaseExample.connection.along NormedBaseExample.path 1 = 0 := by
    have := congrArg (· * star (z : Quaternion ℝ)) hAz
    simpa [mul_assoc, Unitary.mul_star_self_of_mem z.2] using this
  have := along_one_imI
  rw [hA] at this
  norm_num at this

theorem form_false (x v : NormedBaseExample.Base) :
    (FourDimAtlasExample.atlas.connection false).form x v = NormedBaseExample.fourForm x v := by
  simp [FourDimAtlasExample.atlas, NormedTransportAtlas.ofFrames, OpenBaseConnection.onDomain,
    FourDimAtlasExample.frames, BaseUnitaryFrame.gauge, BaseUnitaryFrame.gaugeForm_apply,
    BaseUnitaryFrame.identity, NormedBaseExample.connection]

theorem along_half_imI :
    (NormedBaseExample.connection.along NormedBaseExample.path (1 / 2)).imI = 5 / 8 := by
  simp [OpenBaseConnection.along, NormedBaseExample.connection, NormedBaseExample.path,
    NormedBaseExample.fourForm_apply, Fin.sum_univ_four, NormedBaseExample.generator,
    quatI, quatJ]
  norm_num

def lowerPiece : FourDimAtlasExample.atlas.Piece NormedBaseExample.path 0 (1 / 2) where
  lower := le_rfl
  upper := by norm_num
  ordered := by norm_num
  chart := false
  contains := fun t ht => by
    change t ^ 1 < 3 / 4
    have := ht.2
    rw [pow_one]
    linarith

theorem const_section_not_horizontal (z : unitary (Quaternion ℝ)) :
    ¬ FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path (fun _ => z) := by
  intro h
  obtain ⟨g, hg, hgz⟩ := h lowerPiece
  have hgz' : ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = (z : Quaternion ℝ) := by
    intro t ht
    rw [← hgz t ht]
    change (FourDimAtlasExample.frames false).val (NormedBaseExample.path.pos t) *
      (z : Quaternion ℝ) = _
    simp [FourDimAtlasExample.frames, BaseUnitaryFrame.identity]
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 := hg (1 / 2) hmem
  have h2 : HasDerivWithinAt g 0 (Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) _ (z : Quaternion ℝ)).congr
      (fun t ht => hgz' t ht) (hgz' _ hmem)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num) _ hmem
  have he := hu.eq_deriv _ h1 h2
  rw [hgz' _ hmem] at he
  have hal : (FourDimAtlasExample.atlas.connection lowerPiece.chart).along
      (NormedBaseExample.path.restrict lowerPiece.subset) (1 / 2) =
      NormedBaseExample.connection.along NormedBaseExample.path (1 / 2) := by
    change (FourDimAtlasExample.atlas.connection false).form _ _ = _
    rw [form_false]
    rfl
  rw [hal] at he
  have hAz : NormedBaseExample.connection.along NormedBaseExample.path (1 / 2) *
      (z : Quaternion ℝ) = 0 := neg_eq_zero.mp he
  have hA : NormedBaseExample.connection.along NormedBaseExample.path (1 / 2) = 0 := by
    have := congrArg (· * star (z : Quaternion ℝ)) hAz
    simpa [mul_assoc, Unitary.mul_star_self_of_mem z.2] using this
  have := along_half_imI
  rw [hA] at this
  norm_num at this

theorem horizontal_lift_not_const (z : unitary (Quaternion ℝ)) :
    ∃ f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      FourDimAtlasExample.atlas.IsHorizontal NormedBaseExample.path f ∧
      f ⟨0, le_rfl, zero_le_one⟩ = z ∧ f ≠ fun _ => z := by
  obtain ⟨f, hf, h0⟩ := (FourDimAtlasExample.unique_lift z).exists
  exact ⟨f, hf, h0, fun he => const_section_not_horizontal z (he ▸ hf)⟩

theorem fourDim_const_itinerary :
    Nonempty (FourDimAtlasExample.atlas.Itinerary
      (BaseIntervalPath.const (0 : NormedBaseExample.Base) 0 1) 0 1) :=
  FourDimAtlasExample.atlas.exists_itinerary _ zero_le_one
    (fun _ _ => ⟨false, by change (0 : ℝ) < 3 / 4; norm_num⟩)

example (z : unitary (Quaternion ℝ)) :
    (Classical.choice fourDim_const_itinerary).eval z = z :=
  FourDimAtlasExample.atlas.itinerary_eval_const _ _ z

end AtlasLegacyShapeExample

namespace UnitaryMatrixAtlas
open scoped Matrix.Norms.L2Operator

section Generic
variable {n : Type*} [Fintype n] [DecidableEq n]

example : NormedRing (Matrix n n ℂ) := inferInstance
example : NormedAlgebra ℝ (Matrix n n ℂ) := inferInstance
example : StarRing (Matrix n n ℂ) := inferInstance
example : StarModule ℝ (Matrix n n ℂ) := inferInstance
example : ContinuousStar (Matrix n n ℂ) := inferInstance
example : CompleteSpace (Matrix n n ℂ) := inferInstance

theorem un_existsUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Type*} {ι : Type*}
    (B : NormedTransportAtlas E (Matrix n n ℂ) F ι) {a b : ℝ} (hab : a ≤ b)
    (γ : BaseIntervalPath E a b) (hcover : B.Covers γ) (z : F (γ.pos a)) :
    ∃! f : (t : Icc a b) → F (γ.pos t), B.IsHorizontal γ f ∧ f ⟨a, le_rfl, hab⟩ = z :=
  B.existsUnique_horizontal γ hab hcover z

end Generic

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def X : M2 := !![0, Complex.I; Complex.I, 0]
def Y : M2 := !![0, 1; -1, 0]
def Z : M2 := !![Complex.I, 0; 0, -Complex.I]

def generator : Fin 4 → M2 := ![X, Y, Z, X + Y]

theorem X_anti : star X = -X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.star_apply]
theorem Y_anti : star Y = -Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.star_apply]
theorem Z_anti : star Z = -Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.star_apply]

theorem generator_anti (i : Fin 4) : star (generator i) = -generator i := by
  fin_cases i
  · simp [generator, X_anti]
  · simp [generator, Y_anti]
  · simp [generator, Z_anti]
  · simp only [generator, Fin.reduceFinMk, Matrix.cons_val, star_add, X_anti, Y_anti]
    abel

theorem generator_trace (i : Fin 4) : Matrix.trace (generator i) = 0 := by
  fin_cases i <;> simp [generator, X, Y, Z, Matrix.trace_fin_two_of]

theorem every_coefficient_nonzero (i : Fin 4) : generator i ≠ 0 := by
  intro h
  fin_cases i
  · have := congrArg (fun M : M2 => M 0 1) h; simp [generator, X] at this
  · have := congrArg (fun M : M2 => M 0 1) h; simp [generator, Y] at this
  · have := congrArg (fun M : M2 => M 0 0) h; simp [generator, Z] at this
  · have := congrArg (fun M : M2 => M 0 1) h
    simp [generator, X, Y, Complex.ext_iff] at this

theorem coefficients_noncommute : ¬ Commute (generator 0) (generator 1) := by
  intro h
  have := congrArg (fun M : M2 => M 0 0) h.eq
  simp [generator, X, Y, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at this
  norm_num at this

def fourForm (x : NormedBaseExample.Base) : NormedBaseExample.Base →L[ℝ] M2 :=
  ∑ i : Fin 4, x i • (ContinuousLinearMap.proj i).smulRight (generator i)

@[simp] theorem fourForm_apply (x v : NormedBaseExample.Base) :
    fourForm x v = ∑ i : Fin 4, (x i * v i) • generator i := by
  simp [fourForm, smul_smul]

def connection : OpenBaseConnection NormedBaseExample.Base M2 where
  domain := univ
  isOpen_domain := isOpen_univ
  form := fourForm
  smooth := by unfold fourForm; fun_prop
  anti := by
    intro x _ v
    simp only [fourForm_apply, star_sum, star_smul, star_trivial, generator_anti,
      smul_neg, Finset.sum_neg_distrib]

def u2Atlas : NormedTransportAtlas NormedBaseExample.Base M2 (fun _ => unitary M2) Unit :=
  .ofFrames connection rfl (fun _ => BaseUnitaryFrame.identity) (fun _ => univ)
    (fun _ => isOpen_univ)

theorem u2_existsUnique (z : unitary M2) :
    ∃! f : (t : Icc (0 : ℝ) 1) → unitary M2,
      u2Atlas.IsHorizontal NormedBaseExample.path f ∧ f ⟨0, le_rfl, zero_le_one⟩ = z :=
  u2Atlas.existsUnique_horizontal NormedBaseExample.path zero_le_one
    (fun _ _ => ⟨(), mem_univ _⟩) z

def entryL2 (i j : Fin 2) : M2 →L[ℝ] ℂ :=
  ⟨Matrix.entryLinearMap ℝ ℂ i j, (continuous_apply j).comp (continuous_apply i)⟩

theorem along_trace (t : ℝ) :
    Matrix.trace (connection.along NormedBaseExample.path t) = 0 := by
  simp [OpenBaseConnection.along, connection, Matrix.trace_sum, Matrix.trace_smul,
    generator_trace]

theorem su2_stay (z : unitary M2) (hz : (z : M2).det = 1) :
    ∃ g : ℝ → M2, g 0 = (z : M2) ∧ connection.Horizontal NormedBaseExample.path g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨g, hg0, hg, hu⟩ :=
    connection.exists_horizontal NormedBaseExample.path zero_le_one (fun _ _ => mem_univ _) z
  refine ⟨g, hg0, hg, fun t ht => Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hu t ht, ?_⟩⟩
  have hcont : ContinuousOn g (Icc 0 1) := HasDerivWithinAt.continuousOn hg
  refine PhysProof.MatrixHorizontalLift.matrixLift_det_one
    (fun s => connection.along NormedBaseExample.path s) 1 g
    (fun s _ => along_trace s)
    (PhysProof.MatrixDeterminantDerivative.continuousOn_det g (Icc 0 1)
      (fun i j => (entryL2 i j).continuous.comp_continuousOn hcont))
    (fun s hs i j => (entryL2 i j).hasFDerivAt.comp_hasDerivWithinAt s
      ((hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)))
    (by rw [hg0]; exact hz) t ht

end UnitaryMatrixAtlas

assert_pure_kernel NormedTransportAtlas.horizontal_exists_of_start
assert_pure_kernel NormedTransportAtlas.horizontal_eq_of_start
assert_pure_kernel NormedTransportAtlas.horizontal_exists_of_start_unit
assert_pure_kernel NormedTransportAtlas.horizontal_eq_of_start_unit
assert_pure_kernel NormedTransportAtlas.horizontal_const_of_const
assert_pure_kernel NormedTransportAtlas.gluedLift_const
assert_pure_kernel NormedTransportAtlas.horizontal_const_of_mem_chart
assert_pure_kernel NormedTransportAtlas.itinerary_eval_const
assert_pure_kernel AtlasLegacyShapeExample.fourDim_coversBase
assert_pure_kernel AtlasLegacyShapeExample.unitary_ne_neg
assert_pure_kernel AtlasLegacyShapeExample.flipped_not_horizontal
assert_pure_kernel AtlasLegacyShapeExample.flipped_control_inhabited
assert_pure_kernel AtlasLegacyShapeExample.emptyAtlas_horizontal
assert_pure_kernel AtlasLegacyShapeExample.uniqueness_fails_without_cover
assert_pure_kernel AtlasLegacyShapeExample.const_fails_without_chart
assert_pure_kernel AtlasLegacyShapeExample.const_not_horizontal
assert_pure_kernel AtlasLegacyShapeExample.const_section_not_horizontal
assert_pure_kernel AtlasLegacyShapeExample.horizontal_lift_not_const
assert_pure_kernel AtlasLegacyShapeExample.fourDim_const_itinerary
assert_pure_kernel UnitaryMatrixAtlas.un_existsUnique
assert_pure_kernel UnitaryMatrixAtlas.generator_anti
assert_pure_kernel UnitaryMatrixAtlas.generator_trace
assert_pure_kernel UnitaryMatrixAtlas.every_coefficient_nonzero
assert_pure_kernel UnitaryMatrixAtlas.coefficients_noncommute
assert_pure_kernel UnitaryMatrixAtlas.u2_existsUnique
assert_pure_kernel UnitaryMatrixAtlas.along_trace
assert_pure_kernel UnitaryMatrixAtlas.su2_stay

assert_pure_kernel AtlasLegacyShapeExample.jump_zero
assert_pure_kernel AtlasLegacyShapeExample.jump_one
assert_pure_kernel AtlasLegacyShapeExample.one_ne_neg_one
assert_pure_kernel AtlasLegacyShapeExample.along_one_imI
assert_pure_kernel AtlasLegacyShapeExample.form_false
assert_pure_kernel AtlasLegacyShapeExample.along_half_imI
assert_pure_kernel UnitaryMatrixAtlas.X_anti
assert_pure_kernel UnitaryMatrixAtlas.Y_anti
assert_pure_kernel UnitaryMatrixAtlas.Z_anti
assert_pure_kernel UnitaryMatrixAtlas.fourForm_apply

end PhysProof.UnitaryBundleLift
