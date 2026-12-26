import PhysProof.Physics.QFT.Reconstruction.BorchersSpace
import PhysProof.Physics.QFT.Reconstruction.ContinuationData
import OSReconstruction.SCV.MultipleReflection
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
import OSReconstruction.vNA.Bochner.SemigroupRoots
import OSReconstruction.vNA.Spectral.ComplexSemigroup
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Euclidean Hilbert Space of a Tensor Family — Reflection positivity gives a Hilbert space for all words of fields, on which positive time shifts act as contractions and space shifts as unitaries. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace PhysProof.GNS

section sum

variable {I : Type*} [DecidableEq I] {E : I → Type*} [∀ s, AddCommGroup (E s)]
  [∀ s, Module ℂ (E s)] (K : ∀ s t, E s →ₗ⋆[ℂ] E t →ₗ[ℂ] ℂ)

abbrev BlockSum (E : I → Type*) [∀ s, AddCommGroup (E s)] : Type _ := Π₀ s, E s

def blockSingle (s : I) : E s →ₗ[ℂ] BlockSum E := DFinsupp.lsingle s

def blockLeft (s : I) : E s →ₗ⋆[ℂ] BlockSum E →ₗ[ℂ] ℂ where
  toFun f := DFinsupp.lsum ℂ fun t => K s t f
  map_add' f g := DFinsupp.lhom_ext fun t x => by
    rw [LinearMap.add_apply]
    simp only [DFinsupp.lsum_single, map_add, LinearMap.add_apply]
  map_smul' c f := DFinsupp.lhom_ext fun t x => by
    rw [LinearMap.smul_apply]
    simp only [DFinsupp.lsum_single, LinearMap.map_smulₛₗ, LinearMap.smul_apply]

theorem blockLeft_single (s t : I) (f : E s) (g : E t) :
    blockLeft K s f (blockSingle t g) = K s t f g :=
  DFinsupp.lsum_single (R := ℂ) ℂ (fun t => K s t f) t g

def blockForm : BlockSum E →ₗ⋆[ℂ] BlockSum E →ₗ[ℂ] ℂ where
  toFun := DFinsupp.sumAddHom fun s => (blockLeft K s).toAddMonoidHom
  map_add' := map_add _
  map_smul' c x := by
    induction x using DFinsupp.induction with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | ha s f x _ _ ih =>
      rw [smul_add, map_add, map_add, ih, smul_add, ← DFinsupp.single_smul,
        DFinsupp.sumAddHom_single, DFinsupp.sumAddHom_single]
      exact congrArg (· + _) ((blockLeft K s).map_smulₛₗ c f)

theorem blockForm_single (s t : I) (f : E s) (g : E t) :
    blockForm K (blockSingle s f) (blockSingle t g) = K s t f g := by
  show DFinsupp.sumAddHom (fun s => (blockLeft K s).toAddMonoidHom) (DFinsupp.single s f) _ = _
  rw [DFinsupp.sumAddHom_single]
  exact blockLeft_single K s t f g

theorem directSum_induction₂ {P : BlockSum E → BlockSum E → Prop}
    (zero_left : ∀ y, P 0 y) (zero_right : ∀ x, P x 0)
    (add_left : ∀ x x' y, P x y → P x' y → P (x + x') y)
    (add_right : ∀ x y y', P x y → P x y' → P x (y + y'))
    (single : ∀ (s t : I) (f : E s) (g : E t), P (blockSingle s f) (blockSingle t g))
    (x y : BlockSum E) : P x y := by
  induction x using DFinsupp.induction with
  | h0 => exact zero_left y
  | ha s f x _ _ ih =>
    refine add_left _ _ _ ?_ ih
    clear ih
    induction y using DFinsupp.induction with
    | h0 => exact zero_right _
    | ha t g y _ _ ih => exact add_right _ _ _ (single s t f g) ih

theorem blockForm_symm (hK : ∀ s t f g, conj (K t s g f) = K s t f g) (x y : BlockSum E) :
    conj (blockForm K y x) = blockForm K x y := by
  refine directSum_induction₂ (P := fun x y => conj (blockForm K y x) = blockForm K x y)
    ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero, LinearMap.zero_apply]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro s t f g; rw [blockForm_single, blockForm_single, hK]

theorem blockForm_eq_sum (x y : BlockSum E) (S : Finset I) (hx : ∀ s, s ∉ S → x s = 0)
    (hy : ∀ s, s ∉ S → y s = 0) :
    blockForm K x y = ∑ s ∈ S, ∑ t ∈ S, K s t (x s) (y t) := by
  have key : ∀ z : BlockSum E, (∀ s, s ∉ S → z s = 0) → z = ∑ s ∈ S, blockSingle s (z s) := by
    intro z hz
    refine DFinsupp.ext fun t => ?_
    rw [DFinsupp.finsetSum_apply]
    by_cases ht : t ∈ S
    · rw [Finset.sum_eq_single_of_mem t ht fun s _ hs => DFinsupp.single_eq_of_ne hs.symm]
      exact DFinsupp.single_eq_same.symm
    · rw [hz t ht, Finset.sum_eq_zero fun s hs =>
        DFinsupp.single_eq_of_ne (by rintro rfl; exact ht hs)]
  conv_lhs => rw [key x hx, key y hy]
  simp only [map_sum, LinearMap.sum_apply, blockForm_single]
  exact Finset.sum_comm

omit [∀ s, Module ℂ (E s)] in
theorem exists_support (x : BlockSum E) : ∃ S : Finset I, ∀ s, s ∉ S → x s = 0 := by
  classical
  exact ⟨x.support, fun s hs => DFinsupp.notMem_support_iff.mp hs⟩

end sum

namespace PosForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {B : PosForm V}

theorem norm_vec_sq (x : V) : ‖B.vec x‖ ^ 2 = (B.form x x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), B.inner_vec]
  rfl

theorem norm_form_le (x y : V) : ‖B.form x y‖ ≤ ‖B.vec x‖ * ‖B.vec y‖ := by
  rw [← B.inner_vec]
  exact norm_inner_le_norm _ _

theorem extend_vec_of_le {T : V →ₗ[ℂ] V} (h : ∀ x, ‖B.vec (T x)‖ ≤ ‖B.vec x‖) (x : V) :
    B.extend T (B.vec x) = B.vec (T x) :=
  LinearMap.extendOfNorm_eq B.denseRange_vec ⟨1, fun y => by rw [one_mul]; exact h y⟩ x

theorem norm_extend_le {T : V →ₗ[ℂ] V} (h : ∀ x, ‖B.vec (T x)‖ ≤ ‖B.vec x‖) :
    ‖B.extend T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine B.denseRange_vec.induction_on (p := fun x => ‖B.extend T x‖ ≤ ‖x‖) x
    (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  rw [extend_vec_of_le h]
  exact h x

theorem ext_vec {F G : B.Space →L[ℂ] B.Space} (h : ∀ x, F (B.vec x) = G (B.vec x)) : F = G :=
  ContinuousLinearMap.coeFn_injective
    (B.denseRange_vec.equalizer F.continuous G.continuous (funext h))

theorem isSymmetric_extend {T : V →ₗ[ℂ] V} (h : ∀ x, ‖B.vec (T x)‖ ≤ ‖B.vec x‖)
    (hT : B.Adjointable T T) (x y : B.Space) : ⟪B.extend T x, y⟫_ℂ = ⟪x, B.extend T y⟫_ℂ := by
  refine B.denseRange_vec.induction_on₂
    (p := fun x y => ⟪B.extend T x, y⟫_ℂ = ⟪x, B.extend T y⟫_ℂ) ?_ (fun x y => ?_) x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [extend_vec_of_le h, extend_vec_of_le h, B.inner_vec, B.inner_vec, hT]

end PosForm

end PhysProof.GNS

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open OSReconstruction
open scoped ComplexConjugate SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

abbrev FieldWord (ι : Type) : Type := Σ n : ℕ, Fin n → ι

abbrev OrderedTest (d : ℕ) [NeZero d] (n : ℕ) : Type := euclideanPositiveTimeSubmodule (d := d) n

abbrev OrderedWords (ι : Type) (d : ℕ) [NeZero d] : Type :=
  GNS.BlockSum fun s : FieldWord ι => OrderedTest d s.1

def wordSingle (s : FieldWord ι) : OrderedTest d s.1 →ₗ[ℂ] OrderedWords ι d :=
  GNS.blockSingle (E := fun s : FieldWord ι => OrderedTest d s.1) s

theorem vanishes_osConj_ordered {n m : ℕ} (f : OrderedTest d n) (g : OrderedTest d m) :
    VanishesToInfiniteOrderOnCoincidence (f.1.osConjTensorProduct g.1) :=
  VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    f.1 g.1 f.2 g.2

def osTensor {n m : ℕ} (f : OrderedTest d n) (g : OrderedTest d m) :
    ZeroDiagonalSchwartz d (n + m) := ⟨f.1.osConjTensorProduct g.1, vanishes_osConj_ordered f g⟩

theorem ofClassical_osConj {n m : ℕ} (f : OrderedTest d n) (g : OrderedTest d m) :
    ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct g.1) = osTensor f g :=
  ZeroDiagonalSchwartz.ofClassical_of_vanishes _ (vanishes_osConj_ordered f g)

theorem continuous_osTensor {n m : ℕ} :
    Continuous fun p : OrderedTest d n × OrderedTest d m => osTensor p.1 p.2 :=
  ((SchwartzNPoint.osConjTensorProduct_continuous d).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

namespace IsComplexFamily

variable (h : IsComplexFamily d rep S)

def wordPairing (s t : FieldWord ι) : OrderedTest d s.1 →ₗ⋆[ℂ] OrderedTest d t.1 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g => S (s.1 + t.1) (Fin.append s.2 t.2) (osTensor f g))
    (fun f f' g => (congrArg _ (Subtype.ext
      (SchwartzNPoint.osConjTensorProduct_add_left d f.1 f'.1 g.1))).trans
        ((h.linear _ _).map_add (osTensor f g) (osTensor f' g)))
    (fun c f g => (congrArg _ (Subtype.ext
      (SchwartzNPoint.osConjTensorProduct_smul_left d c f.1 g.1))).trans
        ((h.linear _ _).map_smul (conj c) (osTensor f g)))
    (fun f g g' => (congrArg _ (Subtype.ext
      (SchwartzNPoint.osConjTensorProduct_add_right d f.1 g.1 g'.1))).trans
        ((h.linear _ _).map_add (osTensor f g) (osTensor f g')))
    (fun c f g => (congrArg _ (Subtype.ext
      (SchwartzNPoint.osConjTensorProduct_smul_right d f.1 c g.1))).trans
        ((h.linear _ _).map_smul c (osTensor f g)))

theorem wordPairing_apply (s t : FieldWord ι) (f : OrderedTest d s.1) (g : OrderedTest d t.1) :
    h.wordPairing s t f g = S (s.1 + t.1) (Fin.append s.2 t.2) (osTensor f g) := rfl

theorem wordPairing_symm (s t : FieldWord ι) (f : OrderedTest d s.1) (g : OrderedTest d t.1) :
    conj (h.wordPairing t s g f) = h.wordPairing s t f g := by
  have hh := h.hermitian t.2 s.2 g.1 f.1 (vanishes_osConj_ordered g f) (vanishes_osConj_ordered f g)
  rw [ofClassical_osConj, ofClassical_osConj] at hh
  exact hh

theorem form_nonneg (x : OrderedWords ι d) :
    0 ≤ (GNS.blockForm h.wordPairing x x).re := by
  obtain ⟨T, hT⟩ := GNS.exists_support x
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ T, s.1 < N := ⟨T.sup (fun s => s.1) + 1, fun s hs =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun s : FieldWord ι => s.1) hs)⟩
  have hsub : ∀ s, s ∉ (Finset.range N).sigma (fun n => (Finset.univ : Finset (Fin n → ι))) →
      x s = 0 := fun s hs => hT s fun h' => hs
        (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (hN s h'), Finset.mem_univ _⟩)
  rw [GNS.blockForm_eq_sum _ x x _ hsub hsub]
  refine (h.reflection_positive N (fun n α => (x ⟨n, α⟩).1)
    fun n α => (x ⟨n, α⟩).2).trans_eq (congrArg Complex.re ?_)
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ =>
    congrArg _ (ofClassical_osConj (x ⟨j, α⟩) (x ⟨k, β⟩))

def posForm : GNS.PosForm (OrderedWords ι d) :=
  ⟨GNS.blockForm h.wordPairing, GNS.blockForm_symm _ h.wordPairing_symm, h.form_nonneg⟩

theorem posForm_single (s t : FieldWord ι) (f : OrderedTest d s.1) (g : OrderedTest d t.1) :
    h.posForm.form (wordSingle s f) (wordSingle t g) =
      S (s.1 + t.1) (Fin.append s.2 t.2) (osTensor f g) :=
  (GNS.blockForm_single h.wordPairing s t f g).trans (h.wordPairing_apply s t f g)

def wordVecLinear (s : FieldWord ι) : OrderedTest d s.1 →ₗ[ℂ] h.posForm.Space :=
  h.posForm.vec ∘ₗ wordSingle s

theorem continuous_wordVecLinear (s : FieldWord ι) : Continuous (h.wordVecLinear s) := by
  refine continuous_of_continuousAt_zero (h.wordVecLinear s).toAddMonoidHom ?_
  have hq : Continuous fun f : OrderedTest d s.1 =>
      Real.sqrt (S (s.1 + s.1) (Fin.append s.2 s.2) (osTensor f f)).re :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp ((h.continuous _ _).comp
      (continuous_osTensor.comp (continuous_id.prodMk continuous_id))))
  have hn : ∀ f : OrderedTest d s.1, ‖h.wordVecLinear s f‖ =
      Real.sqrt (S (s.1 + s.1) (Fin.append s.2 s.2) (osTensor f f)).re := fun f => by
    rw [← h.posForm_single, ← Real.sqrt_sq (norm_nonneg (h.wordVecLinear s f))]
    exact congrArg Real.sqrt (GNS.PosForm.norm_vec_sq _)
  show Filter.Tendsto (h.wordVecLinear s) (nhds 0) (nhds (h.wordVecLinear s 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h0 := hq.tendsto 0
  rw [← hn 0, map_zero, norm_zero] at h0
  exact h0.congr fun f => (hn f).symm

def wordVec (n : ℕ) (α : Fin n → ι) : OrderedTest d n →L[ℂ] h.posForm.Space :=
  ⟨h.wordVecLinear ⟨n, α⟩, h.continuous_wordVecLinear ⟨n, α⟩⟩

theorem wordVec_apply (n : ℕ) (α : Fin n → ι) (f : OrderedTest d n) :
    h.wordVec n α f = h.posForm.vec (wordSingle ⟨n, α⟩ f) := rfl

theorem inner_wordVec (n m : ℕ) (α : Fin n → ι) (β : Fin m → ι) (f : OrderedTest d n)
    (g : OrderedTest d m) : ⟪h.wordVec n α f, h.wordVec m β g⟫_ℂ =
      S (n + m) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct g.1)) :=
  by
  rw [ofClassical_osConj]
  exact (h.posForm.inner_vec _ _).trans (h.posForm_single ⟨n, α⟩ ⟨m, β⟩ f g)

end IsComplexFamily

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped ComplexConjugate SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

section vectors

variable {d : ℕ}

def flipSpace (v : SpacetimeDim d) : SpacetimeDim d := -timeReflection d v

theorem mirror_zero (v : SpacetimeDim d) : flipSpace v 0 = v 0 := by
  simp [flipSpace, timeReflection]

theorem mirror_timeShiftVec (t : ℝ) : flipSpace (timeShiftVec d t) = timeShiftVec d t := by
  funext μ
  by_cases hμ : μ = 0 <;> simp [flipSpace, timeReflection, timeShiftVec, hμ]

theorem mirror_add_self (v : SpacetimeDim d) : flipSpace v + v = timeShiftVec d (2 * v 0) := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [flipSpace, timeReflection, timeShiftVec, two_mul]
  · simp [flipSpace, timeReflection, timeShiftVec, hμ]

theorem timeReflection_add_mirror (x v : SpacetimeDim d) :
    timeReflection d (x + flipSpace v) = timeReflection d x - v := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [flipSpace, timeReflection]
    ring
  · simp [flipSpace, timeReflection, hμ, sub_eq_add_neg]

theorem timeShiftVec_add (s t : ℝ) :
    timeShiftVec d s + timeShiftVec d t = timeShiftVec d (s + t) := by
  funext μ
  by_cases hμ : μ = 0 <;> simp [timeShiftVec, hμ]

theorem timeShiftVec_zero : timeShiftVec d 0 = 0 := by
  funext μ
  simp [timeShiftVec]

theorem timeShiftVec_apply_zero (t : ℝ) : timeShiftVec d t 0 = t := by simp [timeShiftVec]

end vectors

variable {ι : Type} [DecidableEq ι] {d : ℕ} [NeZero d]

theorem translate_mem {v : SpacetimeDim d} (hv : 0 ≤ v 0) {n : ℕ} (f : OrderedTest d n) :
    translateSchwartzNPoint (d := d) v f.1 ∈ euclideanPositiveTimeSubmodule (d := d) n := by
  intro x hx i
  have hf := f.2 (tsupport_precomp_subset_OSToWightmanSemigroup
    (f := (f.1 : NPointDomain d n → ℂ)) (h := translateNPointDomain (d := d) (n := n) v)
      (continuous_translateNPointDomain (d := d) v) hx)
  have h1 : 0 < x i 0 - v 0 := (hf i).1
  refine ⟨by linarith, fun j hij => ?_⟩
  have h2 : x i 0 - v 0 < x j 0 - v 0 := (hf i).2 j hij
  linarith

open Classical in
def shiftTest (v : SpacetimeDim d) (n : ℕ) : OrderedTest d n →ₗ[ℂ] OrderedTest d n :=
  if hv : 0 ≤ v 0 then
    (translateSchwartzNPoint (d := d) v).toLinearMap.restrict fun f hf =>
      translate_mem hv (⟨f, hf⟩ : OrderedTest d n)
  else 0

theorem shiftTest_val {v : SpacetimeDim d} (hv : 0 ≤ v 0) {n : ℕ} (f : OrderedTest d n) :
    (shiftTest v n f).1 = translateSchwartzNPoint (d := d) v f.1 := by
  rw [shiftTest, dite_eq_left hv]
  rfl

theorem shiftTest_apply {v : SpacetimeDim d} (hv : 0 ≤ v 0) {n : ℕ} (f : OrderedTest d n)
    (x : NPointDomain d n) : (shiftTest v n f).1 x = f.1 fun i => x i - v := by
  rw [shiftTest_val hv, translateSchwartzNPoint_apply]

def shift (v : SpacetimeDim d) : OrderedWords ι d →ₗ[ℂ] OrderedWords ι d :=
  DFinsupp.mapRange.linearMap fun s : FieldWord ι => shiftTest v s.1

theorem shift_single (v : SpacetimeDim d) (s : FieldWord ι) (f : OrderedTest d s.1) :
    shift v (wordSingle s f) = wordSingle s (shiftTest v s.1 f) :=
  DFinsupp.mapRange_single (hf := fun s => map_zero (shiftTest v s.1))

theorem linearMap_ext_words {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : OrderedWords ι d →ₗ[ℂ] M}
    (h : ∀ (s : FieldWord ι) (f : OrderedTest d s.1), A (wordSingle s f) = B (wordSingle s f)) :
    A = B := DFinsupp.lhom_ext h

theorem shift_zero : shift (0 : SpacetimeDim d) = (LinearMap.id : OrderedWords ι d →ₗ[ℂ] _) :=
  linearMap_ext_words fun s f => by
    rw [shift_single]
    refine congrArg (wordSingle s) (Subtype.ext (SchwartzMap.ext fun x => ?_))
    rw [shiftTest_apply le_rfl]
    simp only [sub_zero]

theorem shift_shift {u v : SpacetimeDim d} (hu : 0 ≤ u 0) (hv : 0 ≤ v 0)
    (x : OrderedWords ι d) : shift u (shift v x) = shift (u + v) x := by
  refine LinearMap.congr_fun (f := shift u ∘ₗ shift v) (linearMap_ext_words fun s f => ?_) x
  rw [LinearMap.comp_apply, shift_single, shift_single, shift_single]
  refine congrArg (wordSingle s) (Subtype.ext (SchwartzMap.ext fun x => ?_))
  rw [shiftTest_apply hu, shiftTest_apply hv, shiftTest_apply (add_nonneg hu hv)]
  simp only [sub_sub]

theorem osTensor_apply {n m : ℕ} (f : OrderedTest d n) (g : OrderedTest d m)
    (x : NPointDomain d (n + m)) : (osTensor f g).1 x =
      conj (f.1 (timeReflectionN d (splitFirst n m x))) * g.1 (splitLast n m x) := rfl

namespace IsComplexFamily

variable [Fintype ι] {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}
  (h : IsComplexFamily d rep S)

include h in
theorem osTensor_shift {n m : ℕ} (γ : Fin (n + m) → ι) {v : SpacetimeDim d} (hv : 0 ≤ v 0)
    (f : OrderedTest d n) (g : OrderedTest d m) :
    S (n + m) γ (osTensor (shiftTest v n f) g) =
      S (n + m) γ (osTensor f (shiftTest (flipSpace v) m g)) := by
  refine (h.translation (n + m) γ (flipSpace v) _ _ fun x => ?_).symm
  rw [osTensor_apply, osTensor_apply, shiftTest_apply hv,
    shiftTest_apply ((mirror_zero v).symm ▸ hv)]
  refine congrArg₂ _ (congrArg (fun y => conj (f.1 y)) (funext fun i => ?_))
    (congrArg g.1 (funext fun i => ?_))
  · exact (timeReflection_add_mirror (x (Fin.castAdd m i)) v).symm
  · exact (add_sub_cancel_right (x (Fin.natAdd n i)) (flipSpace v)).symm

theorem form_shift {v : SpacetimeDim d} (hv : 0 ≤ v 0) :
    h.posForm.Adjointable (shift v) (shift (flipSpace v)) := by
  refine GNS.directSum_induction₂ (P := fun x y => h.posForm.form (shift v x) y =
    h.posForm.form x (shift (flipSpace v) y)) ?_ ?_ ?_ ?_ ?_
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, h, h']
  · intro s t f g
    show h.posForm.form (shift v (wordSingle s f)) (wordSingle t g) =
      h.posForm.form (wordSingle s f) (shift (flipSpace v) (wordSingle t g))
    rw [shift_single, shift_single, posForm_single, posForm_single]
    exact h.osTensor_shift _ hv f g

theorem form_continuousOn (x y : OrderedWords ι d) :
    ContinuousOn (fun t : ℝ => h.posForm.form x (shift (timeShiftVec d t) y)) (Set.Ici 0) := by
  refine GNS.directSum_induction₂ (P := fun x y => ContinuousOn (fun t : ℝ =>
    h.posForm.form x (shift (timeShiftVec d t) y)) (Set.Ici 0)) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simpa only [map_zero, LinearMap.zero_apply] using continuousOn_const
  · intro x; simpa only [map_zero] using continuousOn_const
  · intro x x' y h h'; simpa only [map_add, LinearMap.add_apply] using h.fun_add h'
  · intro x y y' h h'; simpa only [map_add] using h.fun_add h'
  · intro s t f g
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hc : Continuous fun a : Set.Ici (0 : ℝ) =>
        shiftTest (timeShiftVec d a.1) t.1 g := by
      refine Continuous.subtype_mk (p := (· ∈ euclideanPositiveTimeSubmodule (d := d) t.1))
        (f := fun a : Set.Ici (0 : ℝ) => (shiftTest (timeShiftVec d a.1) t.1 g).1) ?_
        fun a => (shiftTest (timeShiftVec d a.1) t.1 g).2
      have hv : Continuous fun a : Set.Ici (0 : ℝ) =>
          (fun _ => timeShiftVec d a.1 : NPointDomain d t.1) := by
        refine continuous_pi fun _ => continuous_pi fun μ => ?_
        by_cases hμ : μ = 0
        · simpa only [timeShiftVec, hμ, ite_true] using continuous_subtypeVal
        · simpa only [timeShiftVec, hμ, ite_false] using continuous_const
      refine ((GNS.continuous_translate g.1).comp hv).congr fun a => SchwartzMap.ext fun x => ?_
      rw [shiftTest_apply ((timeShiftVec_apply_zero a.1).symm ▸ a.2)]
      rfl
    refine ((h.continuous _ (Fin.append s.2 t.2)).comp
      (continuous_osTensor.comp ((continuous_const (y := f)).prodMk hc))).congr fun a => ?_
    refine (h.posForm_single s t f _).symm.trans ?_
    exact congrArg (h.posForm.form (wordSingle s f)) (shift_single _ t g).symm

end IsComplexFamily

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped ComplexConjugate SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

namespace IsComplexFamily

variable (h : IsComplexFamily d rep S)

include h in
theorem osTensor_growth {n m : ℕ} (γ : Fin (n + m) → ι) (f : OrderedTest d n)
    (g : OrderedTest d m) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖S (n + m) γ (osTensor f (shiftTest (timeShiftVec d t) m g))‖ ≤ C * t ^ p := by
  obtain ⟨s, a, b, c, ha, hb, hS⟩ := h.growth
  choose A hA0 hA using fun j : ℕ × ℕ =>
    exists_seminorm_osConjTensorProduct_timeShift_le_polynomial (d := d) j.1 j.2 f.1 g.1
  set p := (n + m) * s
  set K : ℝ := a * b ^ (n + m) * ((n + m).factorial : ℝ) ^ c
  set D : ℝ := (1 + ‖(fun _ => timeShiftVec d 1 : NPointDomain d m)‖) ^ p
  have hK : 0 ≤ K := by positivity
  have hA' : 0 ≤ ∑ j ∈ Finset.Iic (p, p), A j := Finset.sum_nonneg fun j _ => hA0 j
  refine ⟨p, K * ((∑ j ∈ Finset.Iic (p, p), A j) * D), by positivity, fun t ht => ?_⟩
  refine (hS (n + m) γ _).trans ?_
  rw [mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hval : (osTensor f (shiftTest (timeShiftVec d t) m g)).1 =
      f.1.osConjTensorProduct (timeShiftSchwartzNPoint (d := d) t g.1) :=
    congrArg (f.1.osConjTensorProduct)
      (shiftTest_val ((timeShiftVec_apply_zero (d := d) t).symm ▸ zero_le_one.trans ht) g)
  rw [hval, osArityLinearSchwartzSeminorm]
  refine Seminorm.finset_sup_apply_le (by positivity) fun j hj => ?_
  refine (hA j t).trans ?_
  have hj1 : j.1 ≤ p := (Finset.mem_Iic.mp hj).1
  have hw := one_add_norm_timeShiftConfig_pow_le (d := d) (m := m) (s := p) t ht
  rw [mul_assoc]
  refine mul_le_mul (Finset.single_le_sum (fun j _ => hA0 j) hj) ?_ (by positivity) hA'
  exact (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj1).trans hw

theorem form_growth (x y : OrderedWords ι d) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    ‖h.posForm.form x (shift (timeShiftVec d t) y)‖ ≤ C * t ^ p := by
  have add : ∀ u v : ℝ → ℂ, (∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖u t‖ ≤ C * t ^ p) →
      (∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖v t‖ ≤ C * t ^ p) →
        ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖u t + v t‖ ≤ C * t ^ p := by
    rintro u v ⟨p, C, hC, hu⟩ ⟨q, D, hD, hv⟩
    refine ⟨p + q, C + D, by positivity, fun t ht => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((hu t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hC))
      ((hv t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hD))
  refine GNS.directSum_induction₂ (P := fun x y => ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    ‖h.posForm.form x (shift (timeShiftVec d t) y)‖ ≤ C * t ^ p) ?_ ?_ ?_ ?_ ?_ x y
  · intro y
    exact ⟨0, 0, le_rfl, fun t _ => by
      simp only [map_zero, LinearMap.zero_apply, norm_zero, zero_mul, le_refl]⟩
  · intro x
    exact ⟨0, 0, le_rfl, fun t _ => by simp only [map_zero, norm_zero, zero_mul, le_refl]⟩
  · intro x x' y h h'; simpa only [map_add, LinearMap.add_apply] using add _ _ h h'
  · intro x y y' h h'; simpa only [map_add] using add _ _ h h'
  · intro s t f g
    obtain ⟨p, C, hC, hb⟩ := h.osTensor_growth (Fin.append s.2 t.2) f g
    refine ⟨p, C, hC, fun u hu => (congrArg norm ?_).trans_le (hb u hu)⟩
    exact (congrArg (h.posForm.form (wordSingle s f)) (shift_single _ t g)).trans
      (h.posForm_single s t f _)

theorem norm_shift_sq {v : SpacetimeDim d} (hv : 0 ≤ v 0) (x : OrderedWords ι d) :
    ‖h.posForm.vec (shift v x)‖ ^ 2 =
      (h.posForm.form x (shift (timeShiftVec d (2 * v 0)) x)).re := by
  rw [GNS.PosForm.norm_vec_sq, h.form_shift hv, shift_shift ((mirror_zero v).symm ▸ hv) hv,
    mirror_add_self]

theorem norm_shift_sq_le {v : SpacetimeDim d} (hv : 0 ≤ v 0) (x : OrderedWords ι d) :
    ‖h.posForm.vec (shift v x)‖ ^ 2 ≤
      ‖h.posForm.vec x‖ * ‖h.posForm.vec (shift (timeShiftVec d (2 * v 0)) x)‖ := by
  rw [h.norm_shift_sq hv]
  exact (Complex.re_le_norm _).trans (GNS.PosForm.norm_form_le _ _)

theorem norm_timeShift_le {t : ℝ} (ht : 0 < t) (x : OrderedWords ι d) :
    ‖h.posForm.vec (shift (timeShiftVec d t) x)‖ ≤ ‖h.posForm.vec x‖ := by
  set N : ℝ → ℝ := fun t => ‖h.posForm.vec (shift (timeShiftVec d t) x)‖
  have hN0 : N 0 = ‖h.posForm.vec x‖ := by
    simp only [N, timeShiftVec_zero, shift_zero, LinearMap.id_apply]
  have hpos : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ timeShiftVec d t 0 := fun ht =>
    (timeShiftVec_apply_zero _).symm ▸ ht
  have hD : SCV.MultipleReflection.HasDoublingBound N := by
    refine ⟨fun _ _ => norm_nonneg _, norm_nonneg _, fun s hs => ?_⟩
    have := h.norm_shift_sq_le (hpos hs.le) x
    rwa [timeShiftVec_apply_zero, ← hN0] at this
  obtain ⟨p, C, hC, hb⟩ := h.form_growth x x
  have hbound : ∀ T, 1 ≤ T → N T ≤ (C * 2 ^ p + 1) * T ^ (p : ℝ) := by
    intro T hT
    have hsq : N T ^ 2 ≤ C * (2 * T) ^ p := by
      have := h.norm_shift_sq (hpos (zero_le_one.trans hT)) x
      rw [timeShiftVec_apply_zero] at this
      exact this.trans_le ((Complex.re_le_norm _).trans (hb _ (by linarith)))
    have h1 : 1 ≤ T ^ p := one_le_pow₀ hT
    rw [mul_pow] at hsq
    rw [Real.rpow_natCast]
    nlinarith [sq_nonneg (N T - 1 / 2)]
  rw [← hN0]
  exact SCV.MultipleReflection.contraction_of_doubling_and_growth N hD _ p (by positivity)
    (by positivity) hbound t ht

theorem norm_shift_le {v : SpacetimeDim d} (hv : 0 ≤ v 0) (x : OrderedWords ι d) :
    ‖h.posForm.vec (shift v x)‖ ≤ ‖h.posForm.vec x‖ := by
  have hle : ‖h.posForm.vec (shift (timeShiftVec d (2 * v 0)) x)‖ ≤ ‖h.posForm.vec x‖ := by
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, timeShiftVec_zero, shift_zero, LinearMap.id_apply]
    · exact h.norm_timeShift_le (by linarith) x
  have hsq := (h.norm_shift_sq_le hv x).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  exact le_of_sq_le_sq (hsq.trans_eq (sq _).symm) (norm_nonneg _)

end IsComplexFamily

end PhysProof.Bridge

end

noncomputable section

open Complex ContinuousLinearMap
open scoped InnerProductSpace NNReal

namespace PhysProof.Bridge

attribute [-instance] instPartialOrderCLM instStarOrderedRingCLM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectrum_subset_Icc {A : H →L[ℂ] H} (hA : 0 ≤ A) (hn : ‖A‖ ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain hH | hH := subsingleton_or_nontrivial H
  · rw [spectrum.of_subsingleton] at hx
    exact hx.elim
  · have h0 := spectrum_nonneg_of_nonneg hA hx
    have h1 : ‖x‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg h0] at h1
    exact ⟨h0, h1.trans hn⟩

theorem specSemi_sq_le {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖specSemiFRe z u * specSemiFRe z u + specSemiFIm z u * specSemiFIm z u‖ ≤ 1 := by
  rcases le_or_gt u 0 with h | h
  · simp [specSemiFRe, specSemiFIm, h]
  · have hn : ¬ u ≤ 0 := not_le.mpr h
    have he : Real.exp (z.re * Real.log u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz.le
        (Real.log_nonpos h.le hu.2))
    have h0 := Real.exp_pos (z.re * Real.log u)
    simp only [specSemiFRe, specSemiFIm, hn, ite_false]
    rw [show ∀ e c s : ℝ, e * c * (e * c) + e * s * (e * s) = e * e * (s ^ 2 + c ^ 2) from
      fun _ _ _ => by ring, Real.sin_sq_add_cos_sq, mul_one, Real.norm_of_nonneg (by positivity)]
    nlinarith

theorem star_add_I_smul_mul {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    {a b : R} (ha : star a = a) (hb : star b = b) (hab : a * b = b * a) :
    star (a + I • b) * (a + I • b) = a * a + b * b := by
  rw [star_add, star_smul, ha, hb, RCLike.star_def, conj_I]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, neg_smul, smul_add,
    neg_mul, hab]
  rw [smul_neg, smul_smul, I_mul_I, neg_one_smul]
  abel

theorem norm_spectralSemigroupComplex_le_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : 0 ≤ A)
    (hs : spectrum ℝ A ⊆ Set.Icc 0 1) {z : ℂ} (hz : 0 < z.re) :
    ‖spectralSemigroupComplex A hA h0 hs z‖ ≤ 1 := by
  have hre : ContinuousOn (specSemiFRe z) (spectrum ℝ A) :=
    (specSemiFRe_continuousOn_Ici z hz).mono fun _ h => (hs h).1
  have him : ContinuousOn (specSemiFIm z) (spectrum ℝ A) :=
    (specSemiFIm_continuousOn_Ici z hz).mono fun _ h => (hs h).1
  set T := spectralSemigroupComplex A hA h0 hs z with hT
  have ha : star (cfc (specSemiFRe z) A) = cfc (specSemiFRe z) A := IsSelfAdjoint.cfc
  have hb : star (cfc (specSemiFIm z) A) = cfc (specSemiFIm z) A := IsSelfAdjoint.cfc
  have hab : cfc (specSemiFRe z) A * cfc (specSemiFIm z) A =
      cfc (specSemiFIm z) A * cfc (specSemiFRe z) A := cfc_commute_cfc _ _ A
  have hadd := cfc_add (a := A) (fun u => specSemiFRe z u * specSemiFRe z u)
    (fun u => specSemiFIm z u * specSemiFIm z u) (hre.mul hre) (him.mul him)
  have hsq : star T * T = cfc (fun u => specSemiFRe z u * specSemiFRe z u +
      specSemiFIm z u * specSemiFIm z u) A := by
    rw [hadd, cfc_mul _ _ A hre hre,
      cfc_mul _ _ A him him, hT, spectralSemigroupComplex, star_add, star_smul, ha, hb]
    have key := star_add_I_smul_mul ha hb hab
    rwa [star_add, star_smul, ha, hb] at key
  have hle : ‖star T * T‖ ≤ 1 := by
    rw [hsq]
    exact norm_cfc_le zero_le_one fun u hu => specSemi_sq_le hz (hs hu)
  rw [CStarRing.norm_star_mul_self] at hle
  nlinarith [norm_nonneg T]

theorem semigroup_eq_nnrpow {V : Type*} {e : V → H} (he : DenseRange e) {T : ℝ → H →L[ℂ] H}
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t) (h0 : ∀ t, 0 < t → 0 ≤ T t)
    (hc : ∀ x y, ContinuousOn (fun t => ⟪e x, T t (e y)⟫_ℂ) (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    T t = CFC.nnrpow (T 1) t.toNNReal := by
  refine coeFn_injective (he.equalizer (T t).continuous (ContinuousLinearMap.continuous _)
    (funext fun y => ext_inner_left ℂ fun x => congrFun (he.equalizer
      (g := fun x => ⟪x, T t (e y)⟫_ℂ) (h := fun x => ⟪x, CFC.nnrpow (T 1) t.toNNReal (e y)⟫_ℂ)
        (by fun_prop) (by fun_prop) (funext fun x => ?_)) x))
  have hg : ContinuousOn (fun t : ℝ => ⟪e x, CFC.nnrpow (T 1) t.toNNReal (e y)⟫_ℂ) (Set.Ioi 0) :=
    continuousOn_const.inner ((continuousOn_nnrpow_posReal (T 1)).clm_apply continuousOn_const)
  refine Set.EqOn.of_subset_closure (s := Set.Ioi 0 ∩ Set.range ((↑) : ℚ → ℝ)) ?_ (hc x y) hg
    Set.inter_subset_left (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi) ht
  rintro _ ⟨hq, q, rfl⟩
  have hq : 0 < q := by exact_mod_cast (show (0 : ℝ) < q from hq)
  have hnum : 0 < q.num.toNat := by
    have := Rat.num_pos.mpr hq
    omega
  have h := semigroup_rational_eq_positive_qroot (fun t _ => T t)
    (fun s hs t ht => hadd s t hs ht) h0 q.num.toNat q.den hnum q.den_pos
  have hcast : ((q.num.toNat : ℕ) : ℝ) * (q.den : ℝ)⁻¹ = q := by
    rw [← div_eq_mul_inv]
    have hz : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)
    rw [show ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) by exact_mod_cast hz]
    exact_mod_cast Rat.num_div_den q
  have hnn : ((q.num.toNat : ℕ) : ℝ≥0) * (q.den : ℝ≥0)⁻¹ = (q : ℝ).toNNReal := by
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq.le), ← hcast]
    push_cast
    rfl
  simp only [hcast, hnn] at h
  exact congrArg (fun B : H →L[ℂ] H => ⟪e x, B (e y)⟫_ℂ) h

theorem semigroup_nonneg {T : ℝ → H →L[ℂ] H}
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsymm : ∀ t, 0 < t → ∀ x y, ⟪T t x, y⟫_ℂ = ⟪x, T t y⟫_ℂ) {t : ℝ} (ht : 0 < t) :
    0 ≤ T t := by
  have hs : star (T (t / 2)) = T (t / 2) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hsymm _ (half_pos ht))
  have hmul := hadd _ _ (half_pos ht) (half_pos ht)
  rw [add_halves] at hmul
  rw [hmul]
  nth_rw 1 [← hs]
  exact star_mul_self_nonneg _

theorem exists_evolution {V : Type*} {e : V → H} (he : DenseRange e) {T : ℝ → H →L[ℂ] H}
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsymm : ∀ t, 0 < t → ∀ x y, ⟪T t x, y⟫_ℂ = ⟪x, T t y⟫_ℂ)
    (h1 : ‖T 1‖ ≤ 1) (hc : ∀ x y, ContinuousOn (fun t => ⟪e x, T t (e y)⟫_ℂ) (Set.Ioi 0)) :
    ∃ U : ℂ → H →L[ℂ] H, (∀ z, 0 < z.re → ‖U z‖ ≤ 1) ∧
      (∀ x y, DifferentiableOn ℂ (fun z => ⟪x, U z y⟫_ℂ) {z : ℂ | 0 < z.re}) ∧
        ∀ t : ℝ, 0 < t → U t = T t := by
  have h0 : ∀ t, 0 < t → 0 ≤ T t := fun t ht => semigroup_nonneg hadd hsymm ht
  have hA := h0 1 one_pos
  have hs := spectrum_subset_Icc hA h1
  exact ⟨spectralSemigroupComplex (T 1) (IsSelfAdjoint.of_nonneg hA) hA hs,
    fun z hz => norm_spectralSemigroupComplex_le_one _ hA hs hz,
    fun x y => spectralSemigroupComplex_differentiableOn _ _ hA hs x y,
    fun t ht => (spectralSemigroupComplex_ofReal_eq_nnrpow _ _ hA hs t ht).trans
      (semigroup_eq_nnrpow he hadd h0 hc ht).symm⟩

end PhysProof.Bridge

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open OSReconstruction
open scoped InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

namespace IsComplexFamily

variable (h : IsComplexFamily d rep S)

def spaceShift (v : SpacetimeDim d) : h.posForm.Space →L[ℂ] h.posForm.Space :=
  h.posForm.extend (shift v)

theorem spaceShift_vec {v : SpacetimeDim d} (hv : 0 ≤ v 0) (x : OrderedWords ι d) :
    h.spaceShift v (h.posForm.vec x) = h.posForm.vec (shift v x) :=
  GNS.PosForm.extend_vec_of_le (h.norm_shift_le hv) x

theorem norm_spaceShift_le {v : SpacetimeDim d} (hv : 0 ≤ v 0) : ‖h.spaceShift v‖ ≤ 1 :=
  GNS.PosForm.norm_extend_le (h.norm_shift_le hv)

omit [NeZero d] in
theorem timeShiftVec_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ timeShiftVec d t 0 :=
  (timeShiftVec_apply_zero t).symm ▸ ht.le

theorem spaceShift_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    h.spaceShift (timeShiftVec d (s + t)) =
      h.spaceShift (timeShiftVec d s) * h.spaceShift (timeShiftVec d t) :=
  GNS.PosForm.ext_vec fun x => by
    show _ = h.spaceShift (timeShiftVec d s) (h.spaceShift (timeShiftVec d t) (h.posForm.vec x))
    rw [h.spaceShift_vec (timeShiftVec_nonneg (add_pos hs ht)),
      h.spaceShift_vec (timeShiftVec_nonneg ht), h.spaceShift_vec (timeShiftVec_nonneg hs),
      shift_shift (timeShiftVec_nonneg hs) (timeShiftVec_nonneg ht), timeShiftVec_add]

theorem spaceShift_symmetric {t : ℝ} (ht : 0 < t) (x y : h.posForm.Space) :
    ⟪h.spaceShift (timeShiftVec d t) x, y⟫_ℂ = ⟪x, h.spaceShift (timeShiftVec d t) y⟫_ℂ := by
  have hsymm := h.form_shift (timeShiftVec_nonneg (d := d) ht)
  rw [mirror_timeShiftVec] at hsymm
  exact GNS.PosForm.isSymmetric_extend (h.norm_shift_le (timeShiftVec_nonneg ht)) hsymm x y

theorem exists_spaceEvolution : ∃ U : ℂ → h.posForm.Space →L[ℂ] h.posForm.Space,
    (∀ z, 0 < z.re → ‖U z‖ ≤ 1) ∧
      (∀ x y, DifferentiableOn ℂ (fun z => ⟪x, U z y⟫_ℂ) {z : ℂ | 0 < z.re}) ∧
        ∀ t : ℝ, 0 < t → U t = h.spaceShift (timeShiftVec d t) := by
  refine exists_evolution h.posForm.denseRange_vec
    (T := fun t => h.spaceShift (timeShiftVec d t)) (fun s t hs ht => h.spaceShift_add hs ht)
    (fun t ht => h.spaceShift_symmetric ht) (h.norm_spaceShift_le (timeShiftVec_nonneg one_pos))
    fun x y => ((h.form_continuousOn x y).mono Set.Ioi_subset_Ici_self).congr fun t ht => ?_
  rw [h.spaceShift_vec (timeShiftVec_nonneg ht), h.posForm.inner_vec]

end IsComplexFamily

theorem exists_familyHilbert (h : IsComplexFamily d rep S) : Nonempty (FamilyHilbert S) := by
  obtain ⟨U, hU, hd, ht⟩ := h.exists_spaceEvolution
  exact ⟨{
    H := h.posForm.Space
    vec := h.wordVec
    inner_vec := h.inner_wordVec
    translate := h.spaceShift
    norm_translate_le := fun v hv => h.norm_spaceShift_le hv
    translate_vec := fun v hv n α f g hg => by
      rw [h.wordVec_apply, h.wordVec_apply, h.spaceShift_vec hv, shift_single]
      refine congrArg (fun g => h.posForm.vec (wordSingle ⟨n, α⟩ g))
        (Subtype.ext (SchwartzMap.ext fun x => ?_))
      rw [shiftTest_apply hv, hg]
    evolution := U
    norm_evolution_le := hU
    differentiableOn_evolution := hd
    evolution_ofReal := ht }⟩

end PhysProof.Bridge

end
