import PhysProof.Foundations.ItFromBit.BuschTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Gleason's Theorem — Finite d ≥ 3 nonnegative frame/projection Born rule (CKM); d = 2 fails. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open Finset Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

namespace PhysProof.ItFromBit

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure RealFrameFunction where
  toFun : EuclideanSpace ℝ (Fin 3) → ℝ
  weight : ℝ
  nonneg : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → 0 ≤ toFun v
  basis_sum : ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
    ∑ i : Fin 3, toFun (b i) = weight

section Real3CookeKeaneMoran

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private def mkR3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

private theorem mkR3_zero (x y z : ℝ) : mkR3 x y z 0 = x := rfl
private theorem mkR3_one (x y z : ℝ) : mkR3 x y z 1 = y := rfl
private theorem mkR3_two (x y z : ℝ) : mkR3 x y z 2 = z := rfl

private theorem vec3_eta (v : Vec3) : v = mkR3 (v 0) (v 1) (v 2) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem inner_R3_eq (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial]
  ring

private theorem norm_sq_R3_eq (v : Vec3) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R3_eq]
  ring

private theorem norm_eq_one_iff_R3 (v : Vec3) :
    ‖v‖ = 1 ↔ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_sq_R3_eq, h, one_pow]
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 := by rw [norm_sq_R3_eq, h]
    nlinarith [norm_nonneg v]

private def crossR3 (u v : Vec3) : Vec3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

private theorem inner_left_crossR3 (u v : Vec3) : inner ℝ u (crossR3 u v) = 0 := by
  rw [inner_R3_eq]
  simp only [crossR3, mkR3_zero, mkR3_one, mkR3_two]
  ring

private theorem inner_right_crossR3 (u v : Vec3) : inner ℝ v (crossR3 u v) = 0 := by
  rw [inner_R3_eq]
  simp only [crossR3, mkR3_zero, mkR3_one, mkR3_two]
  ring

private theorem norm_crossR3_of_ortho {u v : Vec3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : ‖crossR3 u v‖ = 1 := by
  rw [norm_eq_one_iff_R3] at hu hv ⊢
  rw [inner_R3_eq] at huv
  simp only [crossR3, mkR3_zero, mkR3_one, mkR3_two]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

private def e0R3 : Vec3 := mkR3 1 0 0
private def e1R3 : Vec3 := mkR3 0 1 0
private def e2R3 : Vec3 := mkR3 0 0 1

private theorem norm_e0R3 : ‖e0R3‖ = 1 := by
  rw [norm_eq_one_iff_R3]; simp [e0R3, mkR3_zero, mkR3_one, mkR3_two]

private theorem norm_e1R3 : ‖e1R3‖ = 1 := by
  rw [norm_eq_one_iff_R3]; simp [e1R3, mkR3_zero, mkR3_one, mkR3_two]

private theorem norm_e2R3 : ‖e2R3‖ = 1 := by
  rw [norm_eq_one_iff_R3]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two]

private theorem exists_onb_of_triple {u v w : Vec3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Vec3, b 0 = u ∧ b 1 = v ∧ b 2 = w := by
  let vecs : Fin 3 → Vec3 := ![u, v, w]
  have hcard : Module.finrank ℝ Vec3 = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hortho : Orthonormal ℝ ((Set.univ : Set (Fin 3)).domRestrict vecs) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, _⟩ ⟨j, _⟩
    simp only [Set.domRestrict_apply, vecs, Subtype.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · change ⟪u, u⟫ = 1; rw [real_inner_self_eq_norm_sq, hu, one_pow]
    · exact huv
    · exact huw
    · rw [real_inner_comm]; exact huv
    · change ⟪v, v⟫ = 1; rw [real_inner_self_eq_norm_sq, hv, one_pow]
    · exact hvw
    · rw [real_inner_comm]; exact huw
    · rw [real_inner_comm]; exact hvw
    · change ⟪w, w⟫ = 1; rw [real_inner_self_eq_norm_sq, hw, one_pow]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hortho
  exact ⟨b, hb 0 trivial, hb 1 trivial, hb 2 trivial⟩

private theorem realFrame_sum_triple (f : RealFrameFunction) {u v w : Vec3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    f.toFun u + f.toFun v + f.toFun w = f.weight := by
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_onb_of_triple hu hv hw huv huw hvw
  have hsum := f.basis_sum b
  rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
  exact hsum

private theorem exists_ortho_unit_R3 (u : Vec3) :
    ∃ v : Vec3, ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
  by_cases h0 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨e0R3, norm_e0R3, ?_⟩
    rw [inner_R3_eq, h0.1, h0.2]
    simp [e0R3, mkR3_zero, mkR3_one, mkR3_two]
  · have hr2 : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
      rcases not_and_or.mp h0 with h | h
      · positivity
      · positivity
    let r := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    refine ⟨mkR3 (-u 1 / r) (u 0 / r) 0, ?_, ?_⟩
    · rw [norm_eq_one_iff_R3]
      simp only [mkR3_zero, mkR3_one, mkR3_two]
      have hrsq : r ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt hr2.le
      field_simp [hr.ne']
      linarith
    · rw [inner_R3_eq]
      simp only [mkR3_zero, mkR3_one, mkR3_two]
      ring

private theorem realFrame_map_neg (f : RealFrameFunction) {u : Vec3} (hu : ‖u‖ = 1) :
    f.toFun (-u) = f.toFun u := by
  obtain ⟨v, hv, huv⟩ := exists_ortho_unit_R3 u
  let w := crossR3 u v
  have hw : ‖w‖ = 1 := norm_crossR3_of_ortho hu hv huv
  have huw : inner ℝ u w = 0 := inner_left_crossR3 u v
  have hvw : inner ℝ v w = 0 := inner_right_crossR3 u v
  have h1 := realFrame_sum_triple f hu hv hw huv huw hvw
  have h2 := realFrame_sum_triple f (by simpa using hu : ‖-u‖ = 1) hv hw
    (by rw [inner_neg_left, huv, neg_zero])
    (by rw [inner_neg_left, huw, neg_zero]) hvw
  linarith

private theorem realFrame_le_weight (f : RealFrameFunction) {u : Vec3} (hu : ‖u‖ = 1) :
    f.toFun u ≤ f.weight := by
  obtain ⟨v, hv, huv⟩ := exists_ortho_unit_R3 u
  let w := crossR3 u v
  have hw : ‖w‖ = 1 := norm_crossR3_of_ortho hu hv huv
  have hsum := realFrame_sum_triple f hu hv hw huv (inner_left_crossR3 u v) (inner_right_crossR3 u v)
  linarith [f.nonneg v hv, f.nonneg w hw]

private theorem realFrame_weight_nonneg (f : RealFrameFunction) : 0 ≤ f.weight :=
  (f.nonneg e0R3 norm_e0R3).trans (realFrame_le_weight f norm_e0R3)

private def isometryOfTriple {u v w : Vec3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  (exists_onb_of_triple hu hv hw huv huw hvw).choose.repr.symm

private theorem isometryOfTriple_apply_basis {u v w : Vec3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    isometryOfTriple hu hv hw huv huw hvw e0R3 = u ∧
    isometryOfTriple hu hv hw huv huw hvw e1R3 = v ∧
    isometryOfTriple hu hv hw huv huw hvw e2R3 = w := by
  set b := (exists_onb_of_triple hu hv hw huv huw hvw).choose
  have hspec := (exists_onb_of_triple hu hv hw huv huw hvw).choose_spec
  have he0 : e0R3 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e0R3, mkR3, EuclideanSpace.single]
  have he1 : e1R3 = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e1R3, mkR3, EuclideanSpace.single]
  have he2 : e2R3 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e2R3, mkR3, EuclideanSpace.single]
  refine ⟨?_, ?_, ?_⟩
  · change b.repr.symm e0R3 = u
    rw [he0, OrthonormalBasis.repr_symm_single]
    exact hspec.1
  · change b.repr.symm e1R3 = v
    rw [he1, OrthonormalBasis.repr_symm_single]
    exact hspec.2.1
  · change b.repr.symm e2R3 = w
    rw [he2, OrthonormalBasis.repr_symm_single]
    exact hspec.2.2

private def realFrame_compIsometry (f : RealFrameFunction) (U : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    RealFrameFunction where
  toFun v := f.toFun (U v)
  weight := f.weight
  nonneg v hv := f.nonneg (U v) (by rw [LinearIsometryEquiv.norm_map, hv])
  basis_sum b := f.basis_sum (b.map U)

private def realFrame_shiftSub (f : RealFrameFunction) (c : ℝ)
    (hc : ∀ v : Vec3, ‖v‖ = 1 → c ≤ f.toFun v) : RealFrameFunction where
  toFun v := f.toFun v - c
  weight := f.weight - 3 * c
  nonneg v hv := sub_nonneg.mpr (hc v hv)
  basis_sum b := by
    rw [Finset.sum_sub_distrib, f.basis_sum b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]

private def realFrame_subFrom (f : RealFrameFunction) (M : ℝ)
    (hM : ∀ v : Vec3, ‖v‖ = 1 → f.toFun v ≤ M) : RealFrameFunction where
  toFun v := M - f.toFun v
  weight := 3 * M - f.weight
  nonneg v hv := sub_nonneg.mpr (hM v hv)
  basis_sum b := by
    rw [Finset.sum_sub_distrib, f.basis_sum b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]

private def rotZFun (v : Vec3) : Vec3 := mkR3 (-v 1) (v 0) (v 2)

private def rotZEquiv : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  { toLinearEquiv :=
      { toFun := rotZFun
        invFun := fun v => mkR3 (v 1) (-v 0) (v 2)
        left_inv := fun v => by
          apply WithLp.ofLp_injective 2; funext i
          fin_cases i <;> simp [rotZFun, mkR3]
        right_inv := fun v => by
          apply WithLp.ofLp_injective 2; funext i
          fin_cases i <;> simp [rotZFun, mkR3]
        map_add' := fun u v => by
          apply WithLp.ofLp_injective 2; funext i
          fin_cases i <;> simp [rotZFun, mkR3]
          ring
        map_smul' := fun r v => by
          apply WithLp.ofLp_injective 2; funext i
          fin_cases i <;> simp [rotZFun, mkR3] }
    norm_map' := fun v => by
      change ‖rotZFun v‖ = ‖v‖
      have hsq : ‖rotZFun v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_R3_eq, norm_sq_R3_eq]
        simp only [rotZFun, mkR3_zero, mkR3_one, mkR3_two]
        ring
      nlinarith [norm_nonneg (rotZFun v), norm_nonneg v] }

private def rotAvg (f : RealFrameFunction) : RealFrameFunction where
  toFun v := (f.toFun v + f.toFun (rotZFun v)) / 2
  weight := f.weight
  nonneg v hv := by
    have h1 := f.nonneg v hv
    have h2 := f.nonneg (rotZFun v) (by
      change ‖rotZEquiv v‖ = 1
      rw [LinearIsometryEquiv.norm_map, hv])
    linarith
  basis_sum b := by
    have h1 := f.basis_sum b
    have h2 := f.basis_sum (b.map rotZEquiv)
    have hsum : ∑ i : Fin 3, (f.toFun (b i) + f.toFun (rotZFun (b i))) / 2 =
        ((∑ i : Fin 3, f.toFun (b i)) + ∑ i : Fin 3, f.toFun (rotZFun (b i))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [hsum, h1]
    have h2' : ∑ i : Fin 3, f.toFun (rotZFun (b i)) = f.weight := h2
    rw [h2']
    ring

private theorem rotAvg_e2 (f : RealFrameFunction) :
    (rotAvg f).toFun e2R3 = f.toFun e2R3 := by
  have heq : rotZFun e2R3 = e2R3 := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [rotZFun, e2R3, mkR3]
  change (f.toFun e2R3 + f.toFun (rotZFun e2R3)) / 2 = f.toFun e2R3
  rw [heq]
  ring

private theorem rotAvg_equator (f : RealFrameFunction) {u : Vec3} (hu : ‖u‖ = 1) (hz : u 2 = 0) :
    (rotAvg f).toFun u = (f.weight - f.toFun e2R3) / 2 := by
  have hru : ‖rotZFun u‖ = 1 := by
    change ‖rotZEquiv u‖ = 1; rw [LinearIsometryEquiv.norm_map, hu]
  have heu : inner ℝ e2R3 u = 0 := by
    rw [inner_R3_eq, hz]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two]
  have heru : inner ℝ e2R3 (rotZFun u) = 0 := by
    rw [inner_R3_eq]; simp [e2R3, rotZFun, mkR3_zero, mkR3_one, mkR3_two, hz]
  have huru : inner ℝ u (rotZFun u) = 0 := by
    rw [inner_R3_eq]; simp only [rotZFun, mkR3_zero, mkR3_one, mkR3_two, hz]; ring
  have hsum := realFrame_sum_triple f norm_e2R3 hu hru heu heru huru
  change (f.toFun u + f.toFun (rotZFun u)) / 2 = (f.weight - f.toFun e2R3) / 2
  linarith

private theorem rotAvg_le_bound (f : RealFrameFunction) {v : Vec3} (hv : ‖v‖ = 1) :
    (rotAvg f).toFun v ≤ (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 := by
  by_cases h0 : v 0 = 0 ∧ v 1 = 0
  · have hvsq : (v 2) ^ 2 = 1 := by
      have := (norm_eq_one_iff_R3 v).mp hv
      rw [h0.1, h0.2] at this
      linarith
    have hve2 : v = e2R3 ∨ v = -e2R3 := by
      rcases sq_eq_one_iff.mp hvsq with h2 | h2
      · left; rw [vec3_eta v, h0.1, h0.2, h2]; rfl
      · right; rw [vec3_eta v, h0.1, h0.2, h2]
        apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e2R3, mkR3]
    have hgv : (rotAvg f).toFun v = f.toFun e2R3 := by
      rcases hve2 with rfl | rfl
      · exact rotAvg_e2 f
      · rw [realFrame_map_neg (rotAvg f) norm_e2R3, rotAvg_e2 f]
    have hCnn : 0 ≤ (f.weight - f.toFun e2R3) / 2 := by
      linarith [realFrame_le_weight f norm_e2R3]
    linarith
  · have hr2 : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
      rcases not_and_or.mp h0 with h | h <;> positivity
    let r := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    have hrsq : r ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := Real.sq_sqrt hr2.le
    let u : Vec3 := mkR3 (-v 1 / r) (v 0 / r) 0
    have hu : ‖u‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [u, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hr.ne']; linarith
    have huz : u 2 = 0 := rfl
    have hvu : inner ℝ v u = 0 := by
      rw [inner_R3_eq]; simp only [u, mkR3_zero, mkR3_one, mkR3_two]; ring
    let u' : Vec3 := rotZFun u
    have hu' : ‖u'‖ = 1 := by
      change ‖rotZEquiv u‖ = 1; rw [LinearIsometryEquiv.norm_map, hu]
    have hu'z : u' 2 = 0 := rfl
    let v' : Vec3 := crossR3 v u
    have hv' : ‖v'‖ = 1 := norm_crossR3_of_ortho hv hu hvu
    have h1 := realFrame_sum_triple (rotAvg f) hv hv' hu
      (inner_left_crossR3 v u) hvu (by rw [real_inner_comm]; exact inner_right_crossR3 v u)
    have h2 := realFrame_sum_triple (rotAvg f) norm_e2R3 hu' hu
      (by rw [inner_R3_eq, hu'z]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two])
      (by rw [inner_R3_eq, huz]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two])
      (by rw [inner_R3_eq]; simp only [u', rotZFun, u, mkR3_zero, mkR3_one, mkR3_two]; ring)
    rw [rotAvg_e2, rotAvg_equator f hu' hu'z] at h2
    linarith [(rotAvg f).nonneg v' hv']

private def compH (f : RealFrameFunction) : RealFrameFunction :=
  realFrame_subFrom (rotAvg f) ((f.weight - f.toFun e2R3) / 2 + f.toFun e2R3)
    (fun _ hv => rotAvg_le_bound f hv)

private theorem compH_weight (f : RealFrameFunction) :
    (compH f).weight = (f.weight - f.toFun e2R3) / 2 + 2 * f.toFun e2R3 := by
  change 3 * ((f.weight - f.toFun e2R3) / 2 + f.toFun e2R3) - f.weight = _
  ring

private theorem compH_equator (f : RealFrameFunction) {u : Vec3} (hu : ‖u‖ = 1) (hz : u 2 = 0) :
    (compH f).toFun u = f.toFun e2R3 := by
  change (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 - (rotAvg f).toFun u = f.toFun e2R3
  rw [rotAvg_equator f hu hz]
  ring

private theorem compH_e2 (f : RealFrameFunction) :
    (compH f).toFun e2R3 = (f.weight - f.toFun e2R3) / 2 := by
  change (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 - (rotAvg f).toFun e2R3 = _
  rw [rotAvg_e2]
  ring

private def liftGnom (P : ℂ) : Vec3 :=
  let s := Real.sqrt (P.re ^ 2 + P.im ^ 2 + 1)
  mkR3 (P.re / s) (P.im / s) (1 / s)

private theorem norm_liftGnom (P : ℂ) : ‖liftGnom P‖ = 1 := by
  rw [norm_eq_one_iff_R3]
  simp only [liftGnom, mkR3_zero, mkR3_one, mkR3_two]
  have hpos : 0 < P.re ^ 2 + P.im ^ 2 + 1 := by positivity
  have hs : Real.sqrt (P.re ^ 2 + P.im ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (P.re ^ 2 + P.im ^ 2 + 1) ^ 2 = P.re ^ 2 + P.im ^ 2 + 1 :=
    Real.sq_sqrt hpos.le
  field_simp [hs]
  linarith

private theorem liftGnom_of_pos {v : Vec3} (hv : ‖v‖ = 1) (hz : 0 < v 2) :
    liftGnom ⟨v 0 / v 2, v 1 / v 2⟩ = v := by
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := (norm_eq_one_iff_R3 v).mp hv
  have hrad : (v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 + 1 = (1 / v 2) ^ 2 := by
    field_simp [hz.ne']
    linarith
  have hs : Real.sqrt ((v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 + 1) = 1 / v 2 := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change (v 0 / v 2) / Real.sqrt ((v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 + 1) = v 0
    rw [hs]; field_simp [hz.ne']
  · change (v 1 / v 2) / Real.sqrt ((v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 + 1) = v 1
    rw [hs]; field_simp [hz.ne']
  · change 1 / Real.sqrt ((v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 + 1) = v 2
    rw [hs]; field_simp [hz.ne']

private def gnomStep (P Q : ℂ) : Prop :=
  P.re * Q.re + P.im * Q.im = P.re ^ 2 + P.im ^ 2

private theorem compH_gnom_step (f : RealFrameFunction) {P Q : ℂ} (hstep : gnomStep P Q) :
    (compH f).toFun (liftGnom Q) ≤ (compH f).toFun (liftGnom P) + f.toFun e2R3 := by
  by_cases hP : P = 0
  · subst hP
    have hl0 : liftGnom 0 = e2R3 := by
      apply WithLp.ofLp_injective 2; funext i
      fin_cases i <;> simp [liftGnom, e2R3, mkR3]
    rw [hl0, compH_e2]
    change (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 - (rotAvg f).toFun (liftGnom Q) ≤ _
    linarith [(rotAvg f).nonneg (liftGnom Q) (norm_liftGnom Q)]
  · have hr2 : 0 < P.re ^ 2 + P.im ^ 2 := by
      by_contra hle
      push Not at hle
      have hre : P.re = 0 := by nlinarith
      have him : P.im = 0 := by nlinarith
      exact hP (Complex.ext hre him)
    let r := Real.sqrt (P.re ^ 2 + P.im ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    have hrsq : r ^ 2 = P.re ^ 2 + P.im ^ 2 := Real.sq_sqrt hr2.le
    let u : Vec3 := mkR3 (-P.im / r) (P.re / r) 0
    have hu : ‖u‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [u, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hr.ne']; linarith
    have huz : u 2 = 0 := rfl
    have hPu : inner ℝ (liftGnom P) u = 0 := by
      rw [inner_R3_eq]; simp only [liftGnom, u, mkR3_zero, mkR3_one, mkR3_two]; ring
    let w : Vec3 := crossR3 (liftGnom P) u
    have hw : ‖w‖ = 1 := norm_crossR3_of_ortho (norm_liftGnom P) hu hPu
    have hQw : inner ℝ (liftGnom Q) w = 0 := by
      rw [inner_R3_eq]
      simp only [w, crossR3, liftGnom, u, mkR3_zero, mkR3_one, mkR3_two]
      have hsP : Real.sqrt (P.re ^ 2 + P.im ^ 2 + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsQ : Real.sqrt (Q.re ^ 2 + Q.im ^ 2 + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      unfold gnomStep at hstep
      field_simp [hr.ne', hsP, hsQ]
      nlinarith
    let q' : Vec3 := crossR3 w (liftGnom Q)
    have hq' : ‖q'‖ = 1 := norm_crossR3_of_ortho hw (norm_liftGnom Q)
      (by rw [real_inner_comm]; exact hQw)
    have h1 := realFrame_sum_triple (compH f) (norm_liftGnom P) hu hw hPu
      (inner_left_crossR3 (liftGnom P) u) (inner_right_crossR3 (liftGnom P) u)
    have h2 := realFrame_sum_triple (compH f) (norm_liftGnom Q) hq' hw
      (inner_right_crossR3 w (liftGnom Q))
      hQw (by rw [real_inner_comm]; exact inner_left_crossR3 w (liftGnom Q))
    rw [compH_equator f hu huz] at h1
    linarith [(compH f).nonneg q' hq']

private theorem gnom_three_step {P Q : ℂ} (hP : 0 < ‖P‖) (hPQ : 10 * ‖P‖ ≤ ‖Q‖) :
    ∃ P₀ P₁ : ℂ, gnomStep P P₀ ∧ gnomStep P₀ P₁ ∧ gnomStep P₁ Q := by
  have hPsq : ‖P‖ ^ 2 = P.re ^ 2 + P.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hQsq : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  let Pperp : ℂ := ⟨-P.im, P.re⟩
  let sgn : ℝ := if 0 ≤ Q.re * Pperp.re + Q.im * Pperp.im then 1 else -1
  let P₀ : ℂ := ⟨P.re + 2 * sgn * Pperp.re, P.im + 2 * sgn * Pperp.im⟩
  have hsgn2 : sgn ^ 2 = 1 := by
    simp only [sgn]; split_ifs <;> norm_num
  have hstep1 : gnomStep P P₀ := by
    unfold gnomStep
    simp only [P₀, Pperp]
    ring
  have hP0_sq : P₀.re ^ 2 + P₀.im ^ 2 = 5 * (P.re ^ 2 + P.im ^ 2) := by
    simp only [P₀, Pperp]
    have : (P.re + 2 * sgn * -P.im) ^ 2 + (P.im + 2 * sgn * P.re) ^ 2 =
        (1 + 4 * sgn ^ 2) * (P.re ^ 2 + P.im ^ 2) := by ring
    rw [this, hsgn2]
    ring
  have hP0_pos : 0 < P₀.re ^ 2 + P₀.im ^ 2 := by nlinarith [hPsq]
  have hP0_norm : ‖P₀‖ = Real.sqrt 5 * ‖P‖ := by
    have h1 : ‖P₀‖ ^ 2 = (Real.sqrt 5 * ‖P‖) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hPsq]
      linarith [hP0_sq]
    nlinarith [norm_nonneg P₀, mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg P)]
  have hQP_cs : -(‖Q‖ * ‖P‖) ≤ Q.re * P.re + Q.im * P.im := by
    have hcs : (Q.re * P.re + Q.im * P.im) ^ 2 ≤ (Q.re ^ 2 + Q.im ^ 2) * (P.re ^ 2 + P.im ^ 2) := by
      nlinarith [sq_nonneg (Q.re * P.im - Q.im * P.re)]
    rw [← hQsq, ← hPsq, ← mul_pow] at hcs
    nlinarith [mul_nonneg (norm_nonneg Q) (norm_nonneg P)]
  have hQP0_ge : -(‖Q‖ * ‖P‖) ≤ Q.re * P₀.re + Q.im * P₀.im := by
    have hexp : Q.re * P₀.re + Q.im * P₀.im =
        (Q.re * P.re + Q.im * P.im) + 2 * (sgn * (Q.re * Pperp.re + Q.im * Pperp.im)) := by
      simp only [P₀]; ring
    have hnn : 0 ≤ sgn * (Q.re * Pperp.re + Q.im * Pperp.im) := by
      simp only [sgn]; split_ifs with h <;> nlinarith
    linarith
  have hQP0_le : Q.re * P₀.re + Q.im * P₀.im ≤ ‖Q‖ * ‖P₀‖ := by
    have hcs : (Q.re * P₀.re + Q.im * P₀.im) ^ 2 ≤
        (Q.re ^ 2 + Q.im ^ 2) * (P₀.re ^ 2 + P₀.im ^ 2) := by
      nlinarith [sq_nonneg (Q.re * P₀.im - Q.im * P₀.re)]
    have hP0n : ‖P₀‖ ^ 2 = P₀.re ^ 2 + P₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← hQsq, ← hP0n, ← mul_pow] at hcs
    nlinarith [mul_nonneg (norm_nonneg Q) (norm_nonneg P₀)]
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hdisc_bound : 2 * (P₀.re ^ 2 + P₀.im ^ 2) - (Q.re * P₀.re + Q.im * P₀.im) ≤ ‖Q‖ * ‖P₀‖ := by
    have h1 : 10 * ‖P‖ ^ 2 ≤ ‖Q‖ * ‖P‖ := by nlinarith
    have h2 : ‖Q‖ * ‖P‖ ≤ (Real.sqrt 5 - 1) * (‖Q‖ * ‖P‖) := by nlinarith [norm_nonneg Q]
    rw [hP0_sq, ← hPsq, hP0_norm]
    nlinarith
  have hdisc_bound2 : -(‖Q‖ * ‖P₀‖) ≤ 2 * (P₀.re ^ 2 + P₀.im ^ 2) - (Q.re * P₀.re + Q.im * P₀.im) := by
    linarith
  let a : ℝ := P₀.re ^ 2 + P₀.im ^ 2
  let b : ℝ := Q.re * (-P₀.im) + Q.im * P₀.re
  let c : ℝ := Q.re * P₀.re + Q.im * P₀.im
  let D : ℝ := b ^ 2 - 4 * a * (a - c)
  have hparseval : c ^ 2 + b ^ 2 = (Q.re ^ 2 + Q.im ^ 2) * a := by
    simp only [a, b, c]; ring
  have hD_eq : D = (‖Q‖ * ‖P₀‖) ^ 2 - (2 * a - c) ^ 2 := by
    have hP0n : ‖P₀‖ ^ 2 = a := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [a]; ring
    rw [mul_pow, hQsq, hP0n]
    simp only [D]
    linarith [hparseval]
  have hD_nn : 0 ≤ D := by
    rw [hD_eq]
    nlinarith [norm_nonneg Q, norm_nonneg P₀]
  let t : ℝ := (b + Real.sqrt D) / (2 * a)
  let P₁ : ℂ := ⟨P₀.re + t * (-P₀.im), P₀.im + t * P₀.re⟩
  refine ⟨P₀, P₁, hstep1, ?_, ?_⟩
  · unfold gnomStep; simp only [P₁]; ring
  · unfold gnomStep
    have hquad : a * t ^ 2 - b * t + (a - c) = 0 := by
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
      have hane : a ≠ 0 := hP0_pos.ne'
      have hfrac : a * t ^ 2 - b * t + (a - c) =
          ((b + Real.sqrt D) ^ 2 - 2 * b * (b + Real.sqrt D) + 4 * a * (a - c)) / (4 * a) := by
        simp only [t]
        field_simp [hane]
        ring
      rw [hfrac]
      have hnum : (b + Real.sqrt D) ^ 2 - 2 * b * (b + Real.sqrt D) + 4 * a * (a - c) =
          Real.sqrt D ^ 2 - D := by
        simp only [D]; ring
      rw [hnum, hsqD, sub_self, zero_div]
    have hid : P₁.re * Q.re + P₁.im * Q.im - (P₁.re ^ 2 + P₁.im ^ 2) =
        -(a * t ^ 2 - b * t + (a - c)) := by
      simp only [P₁, a, b, c]; ring
    linarith

private theorem ratio_ten_sq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s ≤ 1 / 2)
    (h30 : 30 * r ≤ s) :
    100 * ((2 - s ^ 2) / s ^ 2) ≤ (1 - r ^ 2) / r ^ 2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos hr)]
  have hr_le_60 : r ≤ 1 / 60 := by linarith
  have h1mr : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
  have h900 : 900 * r ^ 2 ≤ s ^ 2 := by nlinarith
  have h2 : 100 * (2 - s ^ 2) * r ^ 2 ≤ 200 * r ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg r]
  have h3 : (1 / 2 : ℝ) * (900 * r ^ 2) ≤ (1 - r ^ 2) * s ^ 2 := by
    nlinarith [sq_nonneg s, h1mr, h900]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  linarith

private theorem rotAvg_contraction_step (f : RealFrameFunction) (k : ℕ) :
    ∀ v : Vec3, ‖v‖ = 1 → (v 0) ^ 2 + (v 1) ^ 2 ≤ (1 / 4 : ℝ) * (1 / 900 : ℝ) ^ k →
      (rotAvg f).toFun v ≤ (1 / 2 : ℝ) ^ k * ((f.weight - f.toFun e2R3) / 2 + f.toFun e2R3) +
        7 * f.toFun e2R3 := by
  let δ := f.toFun e2R3
  let C := (f.weight - δ) / 2
  have hδnn : 0 ≤ δ := f.nonneg e2R3 norm_e2R3
  induction k with
  | zero =>
    intro v hv _
    have hle := rotAvg_le_bound f hv
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    intro v hv hrbound
    by_cases h0 : v 0 = 0 ∧ v 1 = 0
    · have hvsq : (v 2) ^ 2 = 1 := by
        have := (norm_eq_one_iff_R3 v).mp hv; rw [h0.1, h0.2] at this; linarith
      have hve2 : v = e2R3 ∨ v = -e2R3 := by
        rcases sq_eq_one_iff.mp hvsq with h2 | h2
        · left; rw [vec3_eta v, h0.1, h0.2, h2]; rfl
        · right; rw [vec3_eta v, h0.1, h0.2, h2]
          apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e2R3, mkR3]
      have hgv : (rotAvg f).toFun v = δ := by
        rcases hve2 with rfl | rfl
        · exact rotAvg_e2 f
        · rw [realFrame_map_neg (rotAvg f) norm_e2R3, rotAvg_e2 f]
      have hCnn : 0 ≤ C + δ := by
        simp only [C, δ]; linarith [realFrame_le_weight f norm_e2R3]
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) * (C + δ) := by positivity
      change (rotAvg f).toFun v ≤ (1 / 2 : ℝ) ^ (k + 1) * (C + δ) + 7 * δ
      linarith
    · have hr2_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
        rcases not_and_or.mp h0 with h | h <;> positivity
      let r := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      have hrsq : r ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := Real.sq_sqrt hr2_pos.le
      let s : ℝ := (1 / 2 : ℝ) * (1 / 30 : ℝ) ^ k
      have hs_pos : 0 < s := by positivity
      have hs_sq : s ^ 2 = (1 / 4 : ℝ) * (1 / 900 : ℝ) ^ k := by
        have h30 : ((1 / 30 : ℝ) ^ k) ^ 2 = (1 / 900 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        simp only [s, mul_pow, h30]; norm_num
      have hs_le_half : s ≤ 1 / 2 := by
        have hpow1 : (1 / 30 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        simp only [s]; linarith
      have hr_le_s : 30 * r ≤ s := by
        have h1 : (30 * r) ^ 2 ≤ s ^ 2 := by
          rw [mul_pow, hrsq, hs_sq]
          have hpow : (1 / 900 : ℝ) ^ (k + 1) = (1 / 900 : ℝ) ^ k * (1 / 900 : ℝ) := pow_succ _ k
          rw [hpow] at hrbound
          linarith
        nlinarith [hr_pos, hs_pos]
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
      let c := Real.sqrt (1 - s ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr h1ms2
      have hcsq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1ms2.le
      let q₃ : Vec3 := mkR3 s 0 c
      have hq3_norm : ‖q₃‖ = 1 := by
        rw [norm_eq_one_iff_R3]; simp only [q₃, mkR3_zero, mkR3_one, mkR3_two]; linarith
      let s2 := Real.sqrt 2
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      let q₁ : Vec3 := mkR3 (-c / s2) (1 / s2) (s / s2)
      let q₂ : Vec3 := mkR3 (-c / s2) (-1 / s2) (s / s2)
      have hq1_norm : ‖q₁‖ = 1 := by
        rw [norm_eq_one_iff_R3]; simp only [q₁, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hs2_pos.ne']; linarith
      have hq2_norm : ‖q₂‖ = 1 := by
        rw [norm_eq_one_iff_R3]; simp only [q₂, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hs2_pos.ne']; linarith
      have hq12 : inner ℝ q₁ q₂ = 0 := by
        rw [inner_R3_eq]; simp only [q₁, q₂, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hs2_pos.ne']; linarith
      have hq13 : inner ℝ q₁ q₃ = 0 := by
        rw [inner_R3_eq]; simp only [q₁, q₃, mkR3_zero, mkR3_one, mkR3_two]; ring
      have hq23 : inner ℝ q₂ q₃ = 0 := by
        rw [inner_R3_eq]; simp only [q₂, q₃, mkR3_zero, mkR3_one, mkR3_two]; ring
      have hq_sum := realFrame_sum_triple (compH f) hq1_norm hq2_norm hq3_norm hq12 hq13 hq23
      rw [compH_weight f] at hq_sum
      have hq3_compH : (compH f).toFun q₃ = C + δ - (rotAvg f).toFun q₃ := rfl
      have hq12_sum : (compH f).toFun q₁ + (compH f).toFun q₂ = (rotAvg f).toFun q₃ + δ := by
        change (compH f).toFun q₁ + (compH f).toFun q₂ + (compH f).toFun q₃ = C + 2 * δ at hq_sum
        linarith
      let u : Vec3 := mkR3 (-v 1 / r) (v 0 / r) 0
      have hu : ‖u‖ = 1 := by
        rw [norm_eq_one_iff_R3]; simp only [u, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hr_pos.ne']; linarith
      have huz : u 2 = 0 := rfl
      have hvu : inner ℝ v u = 0 := by
        rw [inner_R3_eq]; simp only [u, mkR3_zero, mkR3_one, mkR3_two]; ring
      let u' : Vec3 := rotZFun u
      have hu' : ‖u'‖ = 1 := by
        change ‖rotZEquiv u‖ = 1; rw [LinearIsometryEquiv.norm_map, hu]
      have hu'z : u' 2 = 0 := rfl
      let v' : Vec3 := crossR3 v u
      have hv' : ‖v'‖ = 1 := norm_crossR3_of_ortho hv hu hvu
      have hv'2 : v' 2 = r := by
        simp only [v', crossR3, u, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hr_pos.ne']
        linarith
      have hgv_eq_hv' : (rotAvg f).toFun v = (compH f).toFun v' := by
        have h1 := realFrame_sum_triple (rotAvg f) hv hv' hu
          (inner_left_crossR3 v u) hvu (by rw [real_inner_comm]; exact inner_right_crossR3 v u)
        have h2 := realFrame_sum_triple (rotAvg f) norm_e2R3 hu' hu
          (by rw [inner_R3_eq, hu'z]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two])
          (by rw [inner_R3_eq, huz]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two])
          (by rw [inner_R3_eq]; simp only [u', rotZFun, u, mkR3_zero, mkR3_one, mkR3_two]; ring)
        rw [rotAvg_e2, rotAvg_equator f hu' hu'z] at h2
        change (rotAvg f).toFun v = C + δ - (rotAvg f).toFun v'
        linarith
      let Q : ℂ := ⟨v' 0 / v' 2, v' 1 / v' 2⟩
      let P1 : ℂ := ⟨q₁ 0 / q₁ 2, q₁ 1 / q₁ 2⟩
      let P2 : ℂ := ⟨q₂ 0 / q₂ 2, q₂ 1 / q₂ 2⟩
      have hv'z_pos : 0 < v' 2 := hv'2 ▸ hr_pos
      have hq1z_pos : 0 < q₁ 2 := by simp only [q₁, mkR3_two]; positivity
      have hq2z_pos : 0 < q₂ 2 := by simp only [q₂, mkR3_two]; positivity
      have hQ_sq : ‖Q‖ ^ 2 = (1 - r ^ 2) / r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hv'sq := (norm_eq_one_iff_R3 v').mp hv'
        rw [hv'2] at hv'sq
        simp only [Q, hv'2]
        field_simp [hr_pos.ne']
        linarith
      have hP1_sq : ‖P1‖ ^ 2 = (2 - s ^ 2) / s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [P1, q₁, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hs_pos.ne', hs2_pos.ne']
        nlinarith only [hcsq, hs2_sq]
      have hP2_sq : ‖P2‖ ^ 2 = (2 - s ^ 2) / s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [P2, q₂, mkR3_zero, mkR3_one, mkR3_two]
        field_simp [hs_pos.ne', hs2_pos.ne']
        nlinarith only [hcsq, hs2_sq]
      have h2ms : 0 < 2 - s ^ 2 := by linarith only [h1ms2]
      have hP1_pos : 0 < ‖P1‖ := by
        have hpos : 0 < ‖P1‖ ^ 2 := by rw [hP1_sq]; exact div_pos h2ms (sq_pos_of_pos hs_pos)
        exact lt_of_le_of_ne (norm_nonneg P1) (Ne.symm (sq_pos_iff.mp hpos))
      have hP2_pos : 0 < ‖P2‖ := by
        have hpos : 0 < ‖P2‖ ^ 2 := by rw [hP2_sq]; exact div_pos h2ms (sq_pos_of_pos hs_pos)
        exact lt_of_le_of_ne (norm_nonneg P2) (Ne.symm (sq_pos_iff.mp hpos))
      have h10_sq : 100 * ((2 - s ^ 2) / s ^ 2) ≤ (1 - r ^ 2) / r ^ 2 :=
        ratio_ten_sq hr_pos hs_pos hs_le_half hr_le_s
      have h10_1 : 10 * ‖P1‖ ≤ ‖Q‖ := by
        have hsq : (10 * ‖P1‖) ^ 2 ≤ ‖Q‖ ^ 2 := by
          rw [mul_pow, hP1_sq, hQ_sq, show (10 : ℝ) ^ 2 = 100 by norm_num]; exact h10_sq
        nlinarith only [hsq, norm_nonneg P1, norm_nonneg Q]
      have h10_2 : 10 * ‖P2‖ ≤ ‖Q‖ := by
        have hsq : (10 * ‖P2‖) ^ 2 ≤ ‖Q‖ ^ 2 := by
          rw [mul_pow, hP2_sq, hQ_sq, show (10 : ℝ) ^ 2 = 100 by norm_num]; exact h10_sq
        nlinarith only [hsq, norm_nonneg P2, norm_nonneg Q]
      obtain ⟨A₁, B₁, hA1, hB1, hC1⟩ := gnom_three_step hP1_pos h10_1
      obtain ⟨A₂, B₂, hA2, hB2, hC2⟩ := gnom_three_step hP2_pos h10_2
      have hQ_lift : liftGnom Q = v' := liftGnom_of_pos hv' hv'z_pos
      have hP1_lift : liftGnom P1 = q₁ := liftGnom_of_pos hq1_norm hq1z_pos
      have hP2_lift : liftGnom P2 = q₂ := liftGnom_of_pos hq2_norm hq2z_pos
      have hstep_1 : (compH f).toFun v' ≤ (compH f).toFun q₁ + 3 * δ := by
        have s1 := compH_gnom_step f hA1
        have s2 := compH_gnom_step f hB1
        have s3 := compH_gnom_step f hC1
        rw [hQ_lift] at s3
        rw [hP1_lift] at s1
        linarith
      have hstep_2 : (compH f).toFun v' ≤ (compH f).toFun q₂ + 3 * δ := by
        have s1 := compH_gnom_step f hA2
        have s2 := compH_gnom_step f hB2
        have s3 := compH_gnom_step f hC2
        rw [hQ_lift] at s3
        rw [hP2_lift] at s1
        linarith
      have hq3_ih : (rotAvg f).toFun q₃ ≤ (1 / 2 : ℝ) ^ k * (C + δ) + 7 * δ := by
        apply ih q₃ hq3_norm
        simp only [q₃, mkR3_zero, mkR3_one]
        linarith [hs_sq]
      rw [hgv_eq_hv']
      have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ']
      rw [hpow_succ]
      change (compH f).toFun v' ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (C + δ) + 7 * δ
      linarith

private theorem realFrame_exists_min (f : RealFrameFunction) :
    ∃ n : Vec3, ‖n‖ = 1 ∧ ∀ v : Vec3, ‖v‖ = 1 → f.toFun n ≤ f.toFun v := by
  let S : Set ℝ := f.toFun '' Metric.sphere (0 : Vec3) 1
  have hSne : S.Nonempty := ⟨f.toFun e0R3, e0R3, by simpa using norm_e0R3, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact f.nonneg v (by simpa using hv)⟩
  let m : ℝ := sInf S
  have hm_le : ∀ v : Vec3, ‖v‖ = 1 → m ≤ f.toFun v := fun v hv =>
    csInf_le hSbdd ⟨v, by simpa using hv, rfl⟩
  let f₀ : RealFrameFunction := realFrame_shiftSub f m hm_le
  have hseq : ∀ j : ℕ, ∃ x : Vec3, x ∈ Metric.sphere (0 : Vec3) 1 ∧
      f₀.toFun x < 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hlt : m < m + 1 / ((j : ℝ) + 1) := by linarith
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne hlt
    exact ⟨x, hx, by change f.toFun x - m < _; linarith⟩
  choose x hx_mem hx_lt using hseq
  have hcomp : IsCompact (Metric.sphere (0 : Vec3) 1) := isCompact_sphere 0 1
  obtain ⟨n, hn_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hx_mem
  have hn : ‖n‖ = 1 := by simpa using hn_mem
  have hf0_n : f₀.toFun n = 0 := by
    apply le_antisymm _ (f₀.nonneg n hn)
    by_contra hpos
    push Not at hpos
    have hWnn : 0 ≤ f₀.weight := realFrame_weight_nonneg f₀
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k * (f₀.weight + 1) < f₀.toFun n / 4 := by
      have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (f₀.weight + 1))
          Filter.atTop (nhds (0 * (f₀.weight + 1))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      rw [zero_mul] at htend
      exact (htend.eventually (gt_mem_nhds (by linarith))).exists
    let ε : ℝ := Real.sqrt ((1 / 4 : ℝ) * (1 / 900 : ℝ) ^ k)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hdist_tend : Filter.Tendsto (fun j => ‖x (φ j) - n‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
    have hinv_tend : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hev1 := hdist_tend.eventually (gt_mem_nhds hε_pos)
    have hev2 := hinv_tend.eventually (gt_mem_nhds (lt_min zero_lt_one (by linarith : 0 < f₀.toFun n / 64)))
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    have hxj : ‖x (φ j)‖ = 1 := by simpa using hx_mem (φ j)
    have hδj_lt : f₀.toFun (x (φ j)) < min (1 : ℝ) (f₀.toFun n / 64) :=
      lt_trans (hx_lt (φ j)) hj2
    have hδj_lt1 : f₀.toFun (x (φ j)) < 1 := lt_of_lt_of_le hδj_lt (min_le_left _ _)
    have hδj_lt64 : f₀.toFun (x (φ j)) < f₀.toFun n / 64 := lt_of_lt_of_le hδj_lt (min_le_right _ _)
    obtain ⟨b₁, hb₁, hxb₁⟩ := exists_ortho_unit_R3 (x (φ j))
    let b₂ := crossR3 (x (φ j)) b₁
    have hb₂ : ‖b₂‖ = 1 := norm_crossR3_of_ortho hxj hb₁ hxb₁
    let U := isometryOfTriple hb₁ hb₂ hxj
      (inner_right_crossR3 (x (φ j)) b₁)
      (by rw [real_inner_comm]; exact hxb₁)
      (by rw [real_inner_comm]; exact inner_left_crossR3 (x (φ j)) b₁)
    have hUspec := isometryOfTriple_apply_basis hb₁ hb₂ hxj
      (inner_right_crossR3 (x (φ j)) b₁)
      (by rw [real_inner_comm]; exact hxb₁)
      (by rw [real_inner_comm]; exact inner_left_crossR3 (x (φ j)) b₁)
    let f₁ := realFrame_compIsometry f₀ U
    let v := U.symm n
    have hv : ‖v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hn]
    have hv_e2 : v 2 = inner ℝ (x (φ j)) n := by
      have h1 : inner ℝ e2R3 v = v 2 := by
        rw [inner_R3_eq]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two]
      rw [← h1, ← U.inner_map_map e2R3 v, hUspec.2.2, LinearIsometryEquiv.apply_symm_apply]
    have hinner_diff : 1 - (inner ℝ (x (φ j)) n) ^ 2 ≤ ‖x (φ j) - n‖ ^ 2 := by
      have hnorm_sub : ‖x (φ j) - n‖ ^ 2 = 2 - 2 * inner ℝ (x (φ j)) n := by
        rw [norm_sub_sq_real, hxj, hn]; ring
      have hcs : |inner ℝ (x (φ j)) n| ≤ 1 := by
        have := abs_real_inner_le_norm (x (φ j)) n
        rwa [hxj, hn, mul_one] at this
      have hle1 : inner ℝ (x (φ j)) n ≤ 1 := (abs_le.mp hcs).2
      have hge1 : -1 ≤ inner ℝ (x (φ j)) n := (abs_le.mp hcs).1
      nlinarith
    have hv01 : (v 0) ^ 2 + (v 1) ^ 2 ≤ (1 / 4 : ℝ) * (1 / 900 : ℝ) ^ k := by
      have hvsq := (norm_eq_one_iff_R3 v).mp hv
      have hε2 : ε ^ 2 = (1 / 4 : ℝ) * (1 / 900 : ℝ) ^ k := Real.sq_sqrt (by positivity)
      have hdist2 : ‖x (φ j) - n‖ ^ 2 ≤ ε ^ 2 := by
        nlinarith [norm_nonneg (x (φ j) - n), hε_pos]
      rw [hv_e2] at hvsq
      linarith
    have hcont := rotAvg_contraction_step f₁ k v hv hv01
    have hf1_e2 : f₁.toFun e2R3 = f₀.toFun (x (φ j)) := by
      change f₀.toFun (U e2R3) = _; rw [hUspec.2.2]
    have hf1_v : f₁.toFun v = f₀.toFun n := by
      change f₀.toFun (U (U.symm n)) = _; rw [LinearIsometryEquiv.apply_symm_apply]
    have hrot_ge : f₀.toFun n / 2 ≤ (rotAvg f₁).toFun v := by
      change f₀.toFun n / 2 ≤ (f₁.toFun v + f₁.toFun (rotZFun v)) / 2
      have hnn := f₁.nonneg (rotZFun v) (by
        change ‖rotZEquiv v‖ = 1; rw [LinearIsometryEquiv.norm_map, hv])
      linarith
    have hCbound : (f₁.weight - f₁.toFun e2R3) / 2 + f₁.toFun e2R3 ≤ f₀.weight + 1 := by
      change (f₀.weight - f₁.toFun e2R3) / 2 + f₁.toFun e2R3 ≤ f₀.weight + 1
      have hnn : 0 ≤ f₁.toFun e2R3 := f₁.nonneg e2R3 norm_e2R3
      linarith
    have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hmul_le : (1 / 2 : ℝ) ^ k * ((f₁.weight - f₁.toFun e2R3) / 2 + f₁.toFun e2R3) ≤
        (1 / 2 : ℝ) ^ k * (f₀.weight + 1) :=
      mul_le_mul_of_nonneg_left hCbound hpow_pos
    linarith
  refine ⟨n, hn, fun v hv => ?_⟩
  have h1 : f.toFun n - m = 0 := hf0_n
  have h2 := hm_le v hv
  linarith

private theorem gnom_compH_iterate_mul (f : RealFrameFunction) (h0 : f.toFun e2R3 = 0)
    (lam : ℝ) (P : ℂ) (k : ℕ) :
    (compH f).toFun (liftGnom ((1 + Complex.I * (lam : ℂ)) ^ k * P)) ≤
      (compH f).toFun (liftGnom P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : gnomStep ((1 + Complex.I * (lam : ℂ)) ^ k * P)
        ((1 + Complex.I * (lam : ℂ)) ^ (k + 1) * P) := by
      set X : ℂ := (1 + Complex.I * (lam : ℂ)) ^ k * P
      have heq : (1 + Complex.I * (lam : ℂ)) ^ (k + 1) * P = (1 + Complex.I * (lam : ℂ)) * X := by
        simp only [X, pow_succ']; ring
      rw [heq]
      unfold gnomStep
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1 := compH_gnom_step f hstep
    rw [h0, add_zero] at h1
    exact h1.trans ih

private theorem compH_gnom_monotone (f : RealFrameFunction) (h0 : f.toFun e2R3 = 0)
    {P Q : ℂ} (hP : 0 < ‖P‖) (hPQ : ‖P‖ < ‖Q‖) :
    (compH f).toFun (liftGnom Q) ≤ (compH f).toFun (liftGnom P) := by
  have hPne : P ≠ 0 := norm_pos_iff.mp hP
  have hQpos : 0 < ‖Q‖ := hP.trans hPQ
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQpos
  let Z : ℂ := Q / P
  let φ : ℝ := Z.arg
  have hφ_le : |φ| ≤ Real.pi := Complex.abs_arg_le_pi Z
  have hratio : ‖P‖ / ‖Q‖ < 1 := (div_lt_one hQpos).mpr hPQ
  have hgap : 0 < 1 - ‖P‖ / ‖Q‖ := by linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (max (4 : ℝ) (2 * Real.pi)) (φ ^ 2 / (2 * (1 - ‖P‖ / ‖Q‖))))
  have hN4 : (4 : ℝ) < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN_gt
  have hNpi : 2 * Real.pi < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_gt
  have hNpos : (0 : ℝ) < N := by linarith
  have hNφ : φ ^ 2 / (2 * (1 - ‖P‖ / ‖Q‖)) < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
  have hθ_half : |φ / N| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    linarith [hφ_le, hNpi]
  have hθ_abs : |φ / N| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcos_pos : 0 < Real.cos (φ / N) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hθ_abs).1], (abs_lt.mp hθ_abs).2⟩
  let lam : ℝ := Real.tan (φ / N)
  let PN : ℂ := (1 + Complex.I * (lam : ℂ)) ^ N * P
  have hstepN : (compH f).toFun (liftGnom PN) ≤ (compH f).toFun (liftGnom P) :=
    gnom_compH_iterate_mul f h0 lam P N
  have h1Ilam : (1 : ℂ) + Complex.I * (lam : ℂ) =
      ((1 / Real.cos (φ / N) : ℝ) : ℂ) * Complex.exp ((φ / N : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have htan : (lam : ℂ) = (Real.sin (φ / N) : ℂ) / (Real.cos (φ / N) : ℂ) := by
      simp only [lam, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    rw [htan]
    have hc : ((Real.cos (φ / N) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hc]
  have hpow : (1 + Complex.I * (lam : ℂ)) ^ N =
      (((1 / Real.cos (φ / N)) ^ N : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [h1Ilam, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    rw [← mul_assoc]
    congr 1
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hNpos.ne')
  have hZ : ((‖Z‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = Z :=
    Complex.norm_mul_exp_arg_mul_I Z
  have hZnorm : ‖Z‖ = ‖Q‖ / ‖P‖ := norm_div Q P
  have hZpos : 0 < ‖Z‖ := by rw [hZnorm]; positivity
  have hPN_eq : PN = (((1 / Real.cos (φ / N)) ^ N * (‖P‖ / ‖Q‖) : ℝ) : ℂ) * Q := by
    simp only [PN, hpow]
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) = ((‖Z‖⁻¹ : ℝ) : ℂ) * Z := by
      have := congrArg (fun w : ℂ => ((‖Z‖⁻¹ : ℝ) : ℂ) * w) hZ
      simp only [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hZpos.ne',
        Complex.ofReal_one, one_mul] at this
      exact this
    rw [hexp]
    have hZP : Z * P = Q := div_mul_cancel₀ Q hPne
    calc (((1 / Real.cos (φ / N)) ^ N : ℝ) : ℂ) * (((‖Z‖⁻¹ : ℝ) : ℂ) * Z) * P
      _ = (((1 / Real.cos (φ / N)) ^ N : ℝ) : ℂ) * ((‖Z‖⁻¹ : ℝ) : ℂ) * (Z * P) := by ring
      _ = (((1 / Real.cos (φ / N)) ^ N * ‖Z‖⁻¹ : ℝ) : ℂ) * Q := by rw [hZP, Complex.ofReal_mul]
      _ = (((1 / Real.cos (φ / N)) ^ N * (‖P‖ / ‖Q‖) : ℝ) : ℂ) * Q := by
          rw [hZnorm, inv_div]
  let t : ℝ := (Real.cos (φ / N)) ^ N * (‖Q‖ / ‖P‖)
  have hcos_lb : 1 - (φ / N) ^ 2 / 2 ≤ Real.cos (φ / N) := Real.one_sub_sq_div_two_le_cos
  have hθ_sq_le : (φ / N) ^ 2 ≤ 1 / 4 := by
    have h1 : |φ / N| ≤ |(1 / 2 : ℝ)| := by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (φ / N) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr h1
    linarith
  have hbern_arg : (-2 : ℝ) ≤ -((φ / N) ^ 2 / 2) := by linarith
  have hbern : 1 + (N : ℝ) * (-((φ / N) ^ 2 / 2)) ≤ (1 + (-((φ / N) ^ 2 / 2))) ^ N :=
    one_add_mul_le_pow hbern_arg N
  have hcosN_ge : 1 - φ ^ 2 / (2 * N) ≤ (Real.cos (φ / N)) ^ N := by
    have h2 : 0 ≤ 1 + (-((φ / N) ^ 2 / 2)) := by linarith
    have hpow_le : (1 + (-((φ / N) ^ 2 / 2))) ^ N ≤ (Real.cos (φ / N)) ^ N :=
      pow_le_pow_left₀ h2 (by linarith) N
    have hsimp : 1 + (N : ℝ) * (-((φ / N) ^ 2 / 2)) = 1 - φ ^ 2 / (2 * N) := by
      field_simp [hNpos.ne']; ring
    linarith
  have hcosN_gt : ‖P‖ / ‖Q‖ < (Real.cos (φ / N)) ^ N := by
    have h1 : φ ^ 2 / (2 * N) < 1 - ‖P‖ / ‖Q‖ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - ‖P‖ / ‖Q‖))).mp hNφ
      linarith
    linarith
  have ht_gt : 1 < t := by
    simp only [t]
    rw [mul_div_assoc', one_lt_div hP]
    exact (div_lt_iff₀ hQpos).mp hcosN_gt
  have hQ_eq : Q = (t : ℂ) * PN := by
    rw [hPN_eq, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul1 : t * ((1 / Real.cos (φ / N)) ^ N * (‖P‖ / ‖Q‖)) = 1 := by
      simp only [t, one_div, inv_pow]
      field_simp [(pow_pos hcos_pos N).ne', hP.ne', hQpos.ne']
    rw [hmul1, Complex.ofReal_one, one_mul]
  let s : ℝ := Real.sqrt (t - 1)
  have hs_sq : s ^ 2 = t - 1 := Real.sq_sqrt (by linarith)
  let M : ℂ := (1 + Complex.I * (s : ℂ)) * PN
  have hstep1 : gnomStep PN M := by
    unfold gnomStep
    simp only [M, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hstep2 : gnomStep M Q := by
    rw [hQ_eq]
    unfold gnomStep
    simp only [M, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hs_sq]
  have hM := compH_gnom_step f hstep1
  have hQ := compH_gnom_step f hstep2
  rw [h0, add_zero] at hM hQ
  exact hQ.trans (hM.trans hstepN)

private theorem compH_height_monotone (f : RealFrameFunction) (h0 : f.toFun e2R3 = 0)
    {u v : Vec3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huz : 0 < u 2) (hvz : 0 < v 2)
    (hlt : u 2 < v 2) : (compH f).toFun u ≤ (compH f).toFun v := by
  by_cases hv1 : v 2 = 1
  · have hv01 : v 0 = 0 ∧ v 1 = 0 := by
      have := (norm_eq_one_iff_R3 v).mp hv; rw [hv1] at this
      exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
        by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
    have hve2 : v = e2R3 := by rw [vec3_eta v, hv01.1, hv01.2, hv1]; rfl
    rw [hve2, compH_e2]
    change (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 - (rotAvg f).toFun u ≤ _
    rw [h0]; linarith [(rotAvg f).nonneg u hu]
  · have hvz_lt : v 2 < 1 := by
      have := (norm_eq_one_iff_R3 v).mp hv
      have hle : v 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact lt_of_le_of_ne hle hv1
    let P : ℂ := ⟨v 0 / v 2, v 1 / v 2⟩
    let Q : ℂ := ⟨u 0 / u 2, u 1 / u 2⟩
    have hPsq : ‖P‖ ^ 2 = (1 - (v 2) ^ 2) / (v 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have := (norm_eq_one_iff_R3 v).mp hv
      simp only [P]; field_simp [hvz.ne']; linarith
    have hQsq : ‖Q‖ ^ 2 = (1 - (u 2) ^ 2) / (u 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have := (norm_eq_one_iff_R3 u).mp hu
      simp only [Q]; field_simp [huz.ne']; linarith
    have hPpos : 0 < ‖P‖ := by
      have : 0 < ‖P‖ ^ 2 := by rw [hPsq]; apply div_pos <;> nlinarith
      nlinarith [norm_nonneg P]
    have hPQ : ‖P‖ < ‖Q‖ := by
      have hsq : ‖P‖ ^ 2 < ‖Q‖ ^ 2 := by
        rw [hPsq, hQsq, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith [norm_nonneg P, norm_nonneg Q]
    have hmon := compH_gnom_monotone f h0 hPpos hPQ
    rw [liftGnom_of_pos hu huz, liftGnom_of_pos hv hvz] at hmon
    exact hmon

private theorem compH_eq_quadratic (f : RealFrameFunction) (h0 : f.toFun e2R3 = 0)
    (v : Vec3) (hv : ‖v‖ = 1) :
    (compH f).toFun v = (f.weight / 2) * (v 2) ^ 2 := by
  let C : ℝ := f.weight / 2
  have hCnn : 0 ≤ C := by simp only [C]; linarith [realFrame_weight_nonneg f]
  have hCe2 : (compH f).toFun e2R3 = C := by rw [compH_e2, h0, sub_zero]
  have hCeq : ∀ u : Vec3, ‖u‖ = 1 → u 2 = 0 → (compH f).toFun u = 0 := fun u hu hz => by
    rw [compH_equator f hu hz, h0]
  have hCw : (compH f).weight = C := by rw [compH_weight, h0]; simp only [C]; ring
  let Φ : ℝ → ℝ := fun t => (compH f).toFun (mkR3 (Real.sqrt (1 - t)) 0 (Real.sqrt t))
  have hΦ_norm : ∀ t, 0 ≤ t → t ≤ 1 → ‖mkR3 (Real.sqrt (1 - t)) 0 (Real.sqrt t)‖ = 1 := by
    intro t ht0 ht1
    rw [norm_eq_one_iff_R3]
    simp only [mkR3_zero, mkR3_one, mkR3_two, Real.sq_sqrt (sub_nonneg.mpr ht1),
      Real.sq_sqrt ht0]
    ring
  have hΦ0 : Φ 0 = 0 := by
    apply hCeq
    · exact hΦ_norm 0 (le_refl 0) zero_le_one
    · simp [mkR3_two]
  have hΦ1 : Φ 1 = C := by
    have : mkR3 (Real.sqrt (1 - 1)) 0 (Real.sqrt 1) = e2R3 := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e2R3, mkR3]
    simp only [Φ, this, hCe2]
  have hΦ_symm_le : ∀ t s, 0 < t → t < 1 → 0 < s → s < 1 - t → Φ t + Φ s ≤ C := by
    intro t s ht0 ht1 hs0 hst
    let u₁ : Vec3 := mkR3 (Real.sqrt (1 - t)) 0 (Real.sqrt t)
    let u₂ : Vec3 := mkR3 (-Real.sqrt t) 0 (Real.sqrt (1 - t))
    have hu1 : ‖u₁‖ = 1 := hΦ_norm t ht0.le ht1.le
    have hu2 : ‖u₂‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [u₂, mkR3_zero, mkR3_one, mkR3_two,
        neg_sq, Real.sq_sqrt ht0.le, Real.sq_sqrt (sub_nonneg.mpr ht1.le)]; ring
    have hu12 : inner ℝ u₁ u₂ = 0 := by
      rw [inner_R3_eq]; simp only [u₁, u₂, mkR3_zero, mkR3_one, mkR3_two]; ring
    have hu1e : inner ℝ u₁ e1R3 = 0 := by
      rw [inner_R3_eq]; simp [u₁, e1R3, mkR3_zero, mkR3_one, mkR3_two]
    have hu2e : inner ℝ u₂ e1R3 = 0 := by
      rw [inner_R3_eq]; simp [u₂, e1R3, mkR3_zero, mkR3_one, mkR3_two]
    have hsum := realFrame_sum_triple (compH f) hu1 hu2 norm_e1R3 hu12 hu1e hu2e
    rw [hCw, hCeq e1R3 norm_e1R3 rfl, add_zero] at hsum
    have hmon : Φ s ≤ (compH f).toFun u₂ :=
      compH_height_monotone f h0 (hΦ_norm s hs0.le (by linarith)) hu2
        (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_lt_sqrt hs0.le hst)
    linarith
  have hΦ_symm_ge : ∀ t r, 0 < t → t < 1 → 1 - t < r → r < 1 → C ≤ Φ t + Φ r := by
    intro t r ht0 ht1 htr hr1
    let u₁ : Vec3 := mkR3 (Real.sqrt (1 - t)) 0 (Real.sqrt t)
    let u₂ : Vec3 := mkR3 (-Real.sqrt t) 0 (Real.sqrt (1 - t))
    have hu1 : ‖u₁‖ = 1 := hΦ_norm t ht0.le ht1.le
    have hu2 : ‖u₂‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [u₂, mkR3_zero, mkR3_one, mkR3_two,
        neg_sq, Real.sq_sqrt ht0.le, Real.sq_sqrt (sub_nonneg.mpr ht1.le)]; ring
    have hu12 : inner ℝ u₁ u₂ = 0 := by
      rw [inner_R3_eq]; simp only [u₁, u₂, mkR3_zero, mkR3_one, mkR3_two]; ring
    have hu1e : inner ℝ u₁ e1R3 = 0 := by
      rw [inner_R3_eq]; simp [u₁, e1R3, mkR3_zero, mkR3_one, mkR3_two]
    have hu2e : inner ℝ u₂ e1R3 = 0 := by
      rw [inner_R3_eq]; simp [u₂, e1R3, mkR3_zero, mkR3_one, mkR3_two]
    have hsum := realFrame_sum_triple (compH f) hu1 hu2 norm_e1R3 hu12 hu1e hu2e
    rw [hCw, hCeq e1R3 norm_e1R3 rfl, add_zero] at hsum
    have hmon : (compH f).toFun u₂ ≤ Φ r :=
      compH_height_monotone f h0 hu2 (hΦ_norm r (by linarith) hr1.le)
        (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_lt_sqrt (by linarith) htr)
    linarith
  have hΦ_triple : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      ∃ e₁ e₂ e₃ : Vec3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
        e₁ 2 = Real.sqrt a ∧ e₂ 2 = Real.sqrt b ∧ e₃ 2 = Real.sqrt c ∧
        (compH f).toFun e₁ + (compH f).toFun e₂ + (compH f).toFun e₃ = C := by
    intro a b c ha hb hc habc
    let s := Real.sqrt (a + b)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = a + b := Real.sq_sqrt (by linarith)
    let e₁ : Vec3 := mkR3 (Real.sqrt b / s) (Real.sqrt (a * c) / s) (Real.sqrt a)
    let e₂ : Vec3 := mkR3 (-Real.sqrt a / s) (Real.sqrt (b * c) / s) (Real.sqrt b)
    let e₃ : Vec3 := mkR3 0 (-s) (Real.sqrt c)
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hsqac : Real.sqrt (a * c) ^ 2 = a * c := Real.sq_sqrt (by positivity)
    have hsqbc : Real.sqrt (b * c) ^ 2 = b * c := Real.sq_sqrt (by positivity)
    have he1 : ‖e₁‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [e₁, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hs_pos.ne']; nlinarith
    have he2 : ‖e₂‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [e₂, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hs_pos.ne']; nlinarith
    have he3 : ‖e₃‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [e₃, mkR3_zero, mkR3_one, mkR3_two]
      nlinarith
    have he12 : inner ℝ e₁ e₂ = 0 := by
      rw [inner_R3_eq]; simp only [e₁, e₂, mkR3_zero, mkR3_one, mkR3_two]
      have hmul : Real.sqrt (a * c) * Real.sqrt (b * c) = c * (Real.sqrt a * Real.sqrt b) := by
        rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le]
        have : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
        calc Real.sqrt a * Real.sqrt c * (Real.sqrt b * Real.sqrt c)
          _ = (Real.sqrt c * Real.sqrt c) * (Real.sqrt a * Real.sqrt b) := by ring
          _ = c * (Real.sqrt a * Real.sqrt b) := by rw [this]
      have hfrac : Real.sqrt b / s * (-Real.sqrt a / s) +
          Real.sqrt (a * c) / s * (Real.sqrt (b * c) / s) + Real.sqrt a * Real.sqrt b =
          (-(Real.sqrt a * Real.sqrt b) + Real.sqrt (a * c) * Real.sqrt (b * c) +
            s ^ 2 * (Real.sqrt a * Real.sqrt b)) / s ^ 2 := by
        field_simp [hs_pos.ne']
      rw [hfrac, hmul, hs_sq]
      have hnum : -(Real.sqrt a * Real.sqrt b) + c * (Real.sqrt a * Real.sqrt b) +
          (a + b) * (Real.sqrt a * Real.sqrt b) = 0 := by
        linear_combination (Real.sqrt a * Real.sqrt b) * habc
      rw [hnum, zero_div]
    have he13 : inner ℝ e₁ e₃ = 0 := by
      rw [inner_R3_eq]; simp only [e₁, e₃, mkR3_zero, mkR3_one, mkR3_two]
      rw [Real.sqrt_mul ha.le]
      field_simp [hs_pos.ne']; ring
    have he23 : inner ℝ e₂ e₃ = 0 := by
      rw [inner_R3_eq]; simp only [e₂, e₃, mkR3_zero, mkR3_one, mkR3_two]
      rw [Real.sqrt_mul hb.le]
      field_simp [hs_pos.ne']; ring
    have hsum := realFrame_sum_triple (compH f) he1 he2 he3 he12 he13 he23
    rw [hCw] at hsum
    exact ⟨e₁, e₂, e₃, he1, he2, he3, rfl, rfl, rfl, hsum⟩
  have hΦ_super : ∀ s₁ s₂ u : ℝ, 0 < s₁ → 0 < s₂ → s₁ + s₂ < u → u < 1 →
      Φ s₁ + Φ s₂ ≤ Φ u := by
    intro s₁ s₂ u hs1 hs2 hlt hu1
    let ε := (u - (s₁ + s₂)) / 4
    have hε : 0 < ε := by simp only [ε]; linarith
    let a := s₁ + ε
    let b := s₂ + ε
    let c := 1 - a - b
    have ha : 0 < a := by simp only [a]; linarith
    have hb : 0 < b := by simp only [b]; linarith
    have hc : 0 < c := by simp only [c, a, b, ε]; linarith
    obtain ⟨e₁, e₂, e₃, he1, he2, he3, hz1, hz2, hz3, hsum⟩ :=
      hΦ_triple a b c ha hb hc (by simp only [a, b, c]; ring)
    let s₃ := (1 - u + c) / 2
    have hs3_pos : 0 < s₃ := by simp only [s₃]; linarith
    have hs3_lt_c : s₃ < c := by simp only [s₃, c, a, b, ε]; linarith
    have hs3_gt_1mu : 1 - u < s₃ := by simp only [s₃, c, a, b, ε]; linarith
    have h1 : Φ s₁ ≤ (compH f).toFun e₁ :=
      compH_height_monotone f h0 (hΦ_norm s₁ hs1.le (by linarith)) he1
        (Real.sqrt_pos.mpr hs1) (hz1 ▸ Real.sqrt_pos.mpr ha)
        (hz1 ▸ Real.sqrt_lt_sqrt hs1.le (by simp only [a]; linarith))
    have h2 : Φ s₂ ≤ (compH f).toFun e₂ :=
      compH_height_monotone f h0 (hΦ_norm s₂ hs2.le (by linarith)) he2
        (Real.sqrt_pos.mpr hs2) (hz2 ▸ Real.sqrt_pos.mpr hb)
        (hz2 ▸ Real.sqrt_lt_sqrt hs2.le (by simp only [b]; linarith))
    have h3 : Φ s₃ ≤ (compH f).toFun e₃ :=
      compH_height_monotone f h0 (hΦ_norm s₃ hs3_pos.le (by linarith)) he3
        (Real.sqrt_pos.mpr hs3_pos) (hz3 ▸ Real.sqrt_pos.mpr hc) (hz3 ▸ Real.sqrt_lt_sqrt hs3_pos.le hs3_lt_c)
    have hsym := hΦ_symm_ge u s₃ (by linarith) hu1 hs3_gt_1mu (by linarith)
    linarith
  have hΦ_sub : ∀ s r₁ r₂ : ℝ, 0 < s → 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 →
      s < r₁ + r₂ → s < 1 → Φ s ≤ Φ r₁ + Φ r₂ := by
    intro s r₁ r₂ hs hr1 hr1' hr2 hr2' hlt hs1
    by_cases hsum1 : 1 < r₁ + r₂
    · have hsym := hΦ_symm_ge r₁ r₂ hr1 hr1' (by linarith) hr2'
      have hleC : Φ s ≤ C := by
        have := realFrame_le_weight (compH f) (hΦ_norm s hs.le hs1.le)
        rwa [hCw] at this
      linarith
    · push Not at hsum1
      let ε := min (min r₁ r₂ / 2) ((r₁ + r₂ - s) / 4)
      have hε : 0 < ε := lt_min (by positivity) (by linarith)
      have hε_r1 : ε ≤ r₁ / 2 := (min_le_left _ _).trans (by linarith [min_le_left r₁ r₂])
      have hε_r2 : ε ≤ r₂ / 2 := (min_le_left _ _).trans (by linarith [min_le_right r₁ r₂])
      have hε_gap : ε ≤ (r₁ + r₂ - s) / 4 := min_le_right _ _
      let a := r₁ - ε
      let b := r₂ - ε
      let c := 1 - a - b
      have ha : 0 < a := by simp only [a]; linarith
      have hb : 0 < b := by simp only [b]; linarith
      have hc : 0 < c := by simp only [c, a, b]; linarith
      obtain ⟨e₁, e₂, e₃, he1, he2, he3, hz1, hz2, hz3, hsum⟩ :=
        hΦ_triple a b c ha hb hc (by simp only [a, b, c]; ring)
      let r₃ := (c + (1 - s)) / 2
      have hr3_gt_c : c < r₃ := by simp only [r₃, c, a, b]; linarith
      have hr3_lt_1ms : r₃ < 1 - s := by simp only [r₃, c, a, b]; linarith
      have h1 : (compH f).toFun e₁ ≤ Φ r₁ :=
        compH_height_monotone f h0 he1 (hΦ_norm r₁ hr1.le hr1'.le)
          (hz1 ▸ Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hr1)
          (hz1 ▸ Real.sqrt_lt_sqrt ha.le (by simp only [a]; linarith))
      have h2 : (compH f).toFun e₂ ≤ Φ r₂ :=
        compH_height_monotone f h0 he2 (hΦ_norm r₂ hr2.le hr2'.le)
          (hz2 ▸ Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr hr2)
          (hz2 ▸ Real.sqrt_lt_sqrt hb.le (by simp only [b]; linarith))
      have h3 : (compH f).toFun e₃ ≤ Φ r₃ :=
        compH_height_monotone f h0 he3 (hΦ_norm r₃ (by linarith) (by linarith))
          (hz3 ▸ Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (by linarith)) (hz3 ▸ Real.sqrt_lt_sqrt hc.le hr3_gt_c)
      have hsym := hΦ_symm_le s r₃ hs hs1 (by linarith) hr3_lt_1ms
      linarith
  have hΦ_nsuper : ∀ (k : ℕ), 1 ≤ k → ∀ x u : ℝ, 0 < x → (k : ℝ) * x < u → u < 1 →
      (k : ℝ) * Φ x ≤ Φ u := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro x u hx hlt hu1
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.zero_add, Nat.cast_one, one_mul] at hlt ⊢
        exact compH_height_monotone f h0 (hΦ_norm x hx.le (by linarith))
          (hΦ_norm u (by linarith) hu1.le) (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_lt_sqrt hx.le hlt)
      · let u' := ((k : ℝ) * x + (u - x)) / 2
        have hku' : (k : ℝ) * x < u' := by
          simp only [u']; push_cast at hlt; linarith
        have hu'x : u' + x < u := by
          simp only [u']; push_cast at hlt; linarith
        have hu'pos : 0 < u' := by
          have : (0 : ℝ) < (k : ℝ) * x := mul_pos (Nat.cast_pos.mpr hkpos) hx
          linarith
        have h1 := ih hkpos x u' hx hku' (by linarith)
        have h2 := hΦ_super u' x u hu'pos hx hu'x hu1
        push_cast
        linarith
  have hΦ_nsub : ∀ (k : ℕ), 1 ≤ k → ∀ s y : ℝ, 0 < s → s < 1 → 0 < y → y < 1 →
      s < (k : ℝ) * y → Φ s ≤ (k : ℝ) * Φ y := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro s y hs hs1 hy hy1 hlt
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.zero_add, Nat.cast_one, one_mul] at hlt ⊢
        exact compH_height_monotone f h0 (hΦ_norm s hs.le hs1.le) (hΦ_norm y hy.le hy1.le)
          (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr hy) (Real.sqrt_lt_sqrt hs.le hlt)
      · by_cases hsy : s < y
        · have h1 := compH_height_monotone f h0 (hΦ_norm s hs.le hs1.le) (hΦ_norm y hy.le hy1.le)
            (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr hy) (Real.sqrt_lt_sqrt hs.le hsy)
          have hΦy_nn : 0 ≤ Φ y := (compH f).nonneg _ (hΦ_norm y hy.le hy1.le)
          push_cast
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        · push Not at hsy
          let s' := (max (s - y) 0 + min ((k : ℝ) * y) 1) / 2
          have hky_pos : 0 < (k : ℝ) * y := mul_pos (Nat.cast_pos.mpr hkpos) hy
          have hs_lt_min : s - y < min ((k : ℝ) * y) 1 := by
            apply lt_min
            · push_cast at hlt; linarith
            · linarith
          have hs'_pos : 0 < s' := by
            have h1 : 0 ≤ max (s - y) 0 := le_max_right _ _
            have h2 : 0 < min ((k : ℝ) * y) 1 := lt_min hky_pos zero_lt_one
            simp only [s']; linarith
          have hs'_lt1 : s' < 1 := by
            have h1 : max (s - y) 0 < 1 := max_lt (by linarith) zero_lt_one
            have h2 : min ((k : ℝ) * y) 1 ≤ 1 := min_le_right _ _
            simp only [s']; linarith
          have hs'_lt_ky : s' < (k : ℝ) * y := by
            have h1 : max (s - y) 0 < (k : ℝ) * y := max_lt (by push_cast at hlt; linarith) hky_pos
            have h2 : min ((k : ℝ) * y) 1 ≤ (k : ℝ) * y := min_le_left _ _
            simp only [s']; linarith
          have hs_lt_sum : s < s' + y := by
            have h1 : s - y ≤ max (s - y) 0 := le_max_left _ _
            simp only [s']; linarith
          have h1 := ih hkpos s' y hs'_pos hs'_lt1 hy hy1 hs'_lt_ky
          have h2 := hΦ_sub s s' y hs hs'_pos hs'_lt1 hy hy1 hs_lt_sum hs1
          push_cast
          linarith
  have hΦ_ge_mul : ∀ t : ℝ, 0 < t → t < 1 → C * t ≤ Φ t := by
    intro t ht0 ht1
    by_contra hlt
    push Not at hlt
    have hΦt_nn : 0 ≤ Φ t := (compH f).nonneg _ (hΦ_norm t ht0.le ht1.le)
    have hCpos : 0 < C := by nlinarith
    have hdiv : Φ t / C < t := (div_lt_iff₀ hCpos).mpr (by linarith)
    have hmax : max 0 (Φ t / C) < t := max_lt ht0 hdiv
    obtain ⟨q, hmaxq, hqt⟩ := exists_rat_btwn hmax
    have hqposR : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmaxq
    have hqdiv : Φ t / C < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmaxq
    have hqpos : 0 < q := by exact_mod_cast hqposR
    let p : ℕ := q.num.toNat
    let m : ℕ := q.den
    have hm_pos : 0 < m := q.pos
    have hp_pos : 0 < p := by
      have hnum : 0 < q.num := Rat.num_pos.mpr hqpos
      omega
    have hqeq : (q : ℝ) = (p : ℝ) / (m : ℝ) := by
      rw [Rat.cast_def]
      have hpz : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hqpos).le
      have hpR : ((q.num : ℤ) : ℝ) = (p : ℝ) := by exact_mod_cast hpz.symm
      rw [hpR]
    have hp_lt_m : (p : ℝ) < (m : ℝ) := by
      have : (q : ℝ) < 1 := hqt.trans ht1
      rw [hqeq, div_lt_one (Nat.cast_pos.mpr hm_pos)] at this
      exact this
    have h1m_lt : 1 / (m : ℝ) < t / (p : ℝ) := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hp_pos)]
      rw [hqeq, div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)] at hqt
      linarith
    let x := (1 / (m : ℝ) + t / (p : ℝ)) / 2
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      have h1 : 1 / (m : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hm_pos)]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        linarith
      have h2 : t / (p : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hp_pos)]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        linarith
      simp only [x]; linarith
    have hpx_lt : (p : ℝ) * x < t := by
      have : x < t / (p : ℝ) := by simp only [x]; linarith
      exact (lt_div_iff₀' (Nat.cast_pos.mpr hp_pos)).mp this
    have h1_lt_mx : 1 < (m : ℝ) * x := by
      have : 1 / (m : ℝ) < x := by simp only [x]; linarith
      have := (div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)).mp this
      linarith
    have hlow : (p : ℝ) * Φ x ≤ Φ t := hΦ_nsuper p hp_pos x t hx_pos hpx_lt ht1
    have hhigh : C ≤ (m : ℝ) * Φ x := by
      by_contra hlt2
      push Not at hlt2
      obtain ⟨n, hn⟩ := exists_nat_gt (C / (C - (m : ℝ) * Φ x))
      let N : ℕ := n + 2
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNgt : C / (C - (m : ℝ) * Φ x) < (N : ℝ) := by
        have : (n : ℝ) < (N : ℝ) := by simp only [N]; push_cast; linarith
        exact hn.trans this
      have hsmall : Φ (1 / (2 * (N : ℝ))) ≤ C / (N : ℝ) := by
        have h1 : (N : ℝ) * (1 / (2 * (N : ℝ))) < 2 / 3 := by
          field_simp [hNpos.ne']; norm_num
        have h2 := hΦ_nsuper N (by omega) (1 / (2 * (N : ℝ))) (2 / 3) (by positivity) h1 (by norm_num)
        have hleC : Φ (2 / 3) ≤ C := by
          have := realFrame_le_weight (compH f) (hΦ_norm (2 / 3) (by norm_num) (by norm_num))
          rwa [hCw] at this
        rw [le_div_iff₀ hNpos]
        linarith
      let s := 1 - 1 / (4 * (N : ℝ))
      have hs0 : 0 < s := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have : 1 / (4 * (N : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hs1 : s < 1 := by
        have : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
        linarith
      have hsym := hΦ_symm_ge s (1 / (2 * (N : ℝ))) hs0 hs1
        (by
          have : 1 - s = 1 / (4 * (N : ℝ)) := by simp only [s]; ring
          rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith)
        (by
          rw [div_lt_one (by positivity)]
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          linarith)
      have hsub := hΦ_nsub m hm_pos s x hs0 hs1 hx_pos hx_lt1 (hs1.trans h1_lt_mx)
      have hCN : C / (N : ℝ) < C - (m : ℝ) * Φ x := by
        rw [div_lt_iff₀ hNpos]
        have := (div_lt_iff₀ (by linarith : 0 < C - (m : ℝ) * Φ x)).mp hNgt
        linarith
      linarith
    have hqmul : (q : ℝ) * C ≤ Φ t := by
      rw [hqeq, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
      have h1 : (p : ℝ) * C ≤ (p : ℝ) * ((m : ℝ) * Φ x) :=
        mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg p)
      have h2 : (m : ℝ) * ((p : ℝ) * Φ x) ≤ (m : ℝ) * Φ t :=
        mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg m)
      nlinarith
    have hqmul_gt : Φ t < (q : ℝ) * C := (div_lt_iff₀ hCpos).mp hqdiv
    linarith
  have hΦ_eq : ∀ t : ℝ, 0 < t → t < 1 → Φ t = C * t := by
    intro t ht0 ht1
    apply le_antisymm _ (hΦ_ge_mul t ht0 ht1)
    by_contra hgt
    push Not at hgt
    let δ := (Φ t - C * t) / (2 * (C + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    let s := (1 - t) - min ((1 - t) / 2) δ
    have hs0 : 0 < s := by linarith [min_le_left ((1 - t) / 2) δ]
    have hst : s < 1 - t := by
      have : 0 < min ((1 - t) / 2) δ := lt_min (by linarith) hδ
      linarith
    have h1 := hΦ_ge_mul s hs0 (by linarith)
    have h2 := hΦ_symm_le t s ht0 ht1 hs0 hst
    have hδle : 1 - t - s ≤ δ := by
      simp only [s]; linarith [min_le_right ((1 - t) / 2) δ]
    have hCδ : C * (1 - t - s) < Φ t - C * t := by
      have h3 : C * (1 - t - s) ≤ C * δ := mul_le_mul_of_nonneg_left hδle hCnn
      have h4 : C * δ < Φ t - C * t := by
        simp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < 2 * (C + 1))]
        nlinarith
      linarith
    linarith
  rcases eq_or_ne (v 2) 0 with hz0 | hzne
  · rw [hCeq v hv hz0, hz0]; ring
  · have hpos_case : ∀ w : Vec3, ‖w‖ = 1 → 0 < w 2 → (compH f).toFun w = C * (w 2) ^ 2 := by
      intro w hw hwz
      by_cases hw1 : w 2 = 1
      · have hw01 : w 0 = 0 ∧ w 1 = 0 := by
          have := (norm_eq_one_iff_R3 w).mp hw; rw [hw1] at this
          exact ⟨by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)],
            by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]⟩
        have hwe2 : w = e2R3 := by rw [vec3_eta w, hw01.1, hw01.2, hw1]; rfl
        rw [hwe2, hCe2, e2R3, mkR3_two]; ring
      · have hwz_lt : w 2 < 1 := by
          have := (norm_eq_one_iff_R3 w).mp hw
          exact lt_of_le_of_ne (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]) hw1
        have hwz2_0 : 0 < (w 2) ^ 2 := sq_pos_of_pos hwz
        have hwz2_1 : (w 2) ^ 2 < 1 := by nlinarith
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          let r := min ((1 + (w 2) ^ 2) / 2) ((w 2) ^ 2 + ((compH f).toFun w - C * (w 2) ^ 2) / (2 * (C + 1)))
          have hr_gt : (w 2) ^ 2 < r := lt_min (by linarith) (by
            have : 0 < ((compH f).toFun w - C * (w 2) ^ 2) / (2 * (C + 1)) :=
              div_pos (by linarith) (by linarith)
            linarith)
          have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hmon : (compH f).toFun w ≤ Φ r :=
            compH_height_monotone f h0 hw (hΦ_norm r (by linarith) hr_lt1.le)
              hwz (Real.sqrt_pos.mpr (by linarith))
              (by rw [← Real.sqrt_sq hwz.le]; exact Real.sqrt_lt_sqrt hwz2_0.le hr_gt)
          rw [hΦ_eq r (by linarith) hr_lt1] at hmon
          have hr_le : r - (w 2) ^ 2 ≤ ((compH f).toFun w - C * (w 2) ^ 2) / (2 * (C + 1)) := by
            linarith [min_le_right ((1 + (w 2) ^ 2) / 2)
              ((w 2) ^ 2 + ((compH f).toFun w - C * (w 2) ^ 2) / (2 * (C + 1)))]
          have hCr : C * (r - (w 2) ^ 2) < (compH f).toFun w - C * (w 2) ^ 2 := by
            have h3 := mul_le_mul_of_nonneg_left hr_le hCnn
            have h4 : C * (((compH f).toFun w - C * (w 2) ^ 2) / (2 * (C + 1))) <
                (compH f).toFun w - C * (w 2) ^ 2 := by
              rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < 2 * (C + 1))]
              nlinarith
            linarith
          linarith
        · by_contra hlt
          push Not at hlt
          let s := max ((w 2) ^ 2 / 2) ((w 2) ^ 2 - (C * (w 2) ^ 2 - (compH f).toFun w) / (2 * (C + 1)))
          have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hs_lt : s < (w 2) ^ 2 := max_lt (by linarith) (by
            have : 0 < (C * (w 2) ^ 2 - (compH f).toFun w) / (2 * (C + 1)) :=
              div_pos (by linarith) (by linarith)
            linarith)
          have hmon : Φ s ≤ (compH f).toFun w :=
            compH_height_monotone f h0 (hΦ_norm s hs_pos.le (by linarith)) hw
              (Real.sqrt_pos.mpr hs_pos) hwz
              (by rw [← Real.sqrt_sq hwz.le]; exact Real.sqrt_lt_sqrt hs_pos.le hs_lt)
          rw [hΦ_eq s hs_pos (by linarith)] at hmon
          have hs_le : (w 2) ^ 2 - s ≤ (C * (w 2) ^ 2 - (compH f).toFun w) / (2 * (C + 1)) := by
            linarith [le_max_right ((w 2) ^ 2 / 2)
              ((w 2) ^ 2 - (C * (w 2) ^ 2 - (compH f).toFun w) / (2 * (C + 1)))]
          have hCs : C * ((w 2) ^ 2 - s) < C * (w 2) ^ 2 - (compH f).toFun w := by
            have h3 := mul_le_mul_of_nonneg_left hs_le hCnn
            have h4 : C * ((C * (w 2) ^ 2 - (compH f).toFun w) / (2 * (C + 1))) <
                C * (w 2) ^ 2 - (compH f).toFun w := by
              rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < 2 * (C + 1))]
              nlinarith
            linarith
          linarith
    rcases lt_or_gt_of_ne hzne with hneg | hpos
    · have hnv : ‖-v‖ = 1 := by simpa using hv
      have hnz : 0 < (-v) 2 := by change 0 < -(v 2); linarith
      have h1 := hpos_case (-v) hnv hnz
      rw [realFrame_map_neg (compH f) hv] at h1
      have hsq : ((-v) 2) ^ 2 = (v 2) ^ 2 := by change (-(v 2)) ^ 2 = (v 2) ^ 2; ring
      rwa [hsq] at h1
    · exact hpos_case v hv hpos

private theorem realFrame_rotZ_sum_of_zero (f : RealFrameFunction) (h0 : f.toFun e2R3 = 0)
    (v : Vec3) (hv : ‖v‖ = 1) :
    f.toFun v + f.toFun (rotZFun v) = f.weight * ((v 0) ^ 2 + (v 1) ^ 2) := by
  have h1 := compH_eq_quadratic f h0 v hv
  have h2 : (compH f).toFun v = f.weight / 2 - (f.toFun v + f.toFun (rotZFun v)) / 2 := by
    change (f.weight - f.toFun e2R3) / 2 + f.toFun e2R3 -
      (f.toFun v + f.toFun (rotZFun v)) / 2 = _
    rw [h0]; ring
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 = 1 - (v 2) ^ 2 := by
    linarith [(norm_eq_one_iff_R3 v).mp hv]
  rw [hvsq]
  linarith

private theorem realFrame_rot_any_sum_of_zero (f : RealFrameFunction) {p : Vec3} (hp : ‖p‖ = 1)
    (h0 : f.toFun p = 0) (v : Vec3) (hv : ‖v‖ = 1) :
    f.toFun v ≤ f.weight * (1 - (inner ℝ v p) ^ 2) := by
  obtain ⟨b₁, hb₁, hpb₁⟩ := exists_ortho_unit_R3 p
  let b₂ := crossR3 p b₁
  have hb₂ : ‖b₂‖ = 1 := norm_crossR3_of_ortho hp hb₁ hpb₁
  let U := isometryOfTriple hb₁ hb₂ hp
    (inner_right_crossR3 p b₁)
    (by rw [real_inner_comm]; exact hpb₁)
    (by rw [real_inner_comm]; exact inner_left_crossR3 p b₁)
  have hUspec := isometryOfTriple_apply_basis hb₁ hb₂ hp
    (inner_right_crossR3 p b₁)
    (by rw [real_inner_comm]; exact hpb₁)
    (by rw [real_inner_comm]; exact inner_left_crossR3 p b₁)
  let f₁ := realFrame_compIsometry f U
  have hf1_0 : f₁.toFun e2R3 = 0 := by change f.toFun (U e2R3) = 0; rw [hUspec.2.2, h0]
  let w := U.symm v
  have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hv]
  have hsum := realFrame_rotZ_sum_of_zero f₁ hf1_0 w hw
  have hrot_nn : 0 ≤ f₁.toFun (rotZFun w) :=
    f₁.nonneg (rotZFun w) (by change ‖rotZEquiv w‖ = 1; rw [LinearIsometryEquiv.norm_map, hw])
  have hw_e2 : w 2 = inner ℝ v p := by
    have h1 : inner ℝ w e2R3 = w 2 := by
      rw [inner_R3_eq]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two]
    rw [← h1, ← U.inner_map_map w e2R3, hUspec.2.2, LinearIsometryEquiv.apply_symm_apply]
  have hwsq : (w 0) ^ 2 + (w 1) ^ 2 = 1 - (inner ℝ v p) ^ 2 := by
    have := (norm_eq_one_iff_R3 w).mp hw; rw [hw_e2] at this; linarith
  have hf1_w : f₁.toFun w = f.toFun v := by
    change f.toFun (U (U.symm v)) = _; rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hf1_w] at hsum
  change f.toFun v + f₁.toFun (rotZFun w) = f.weight * ((w 0) ^ 2 + (w 1) ^ 2) at hsum
  rw [hwsq] at hsum
  linarith

private theorem sorted_simplex_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hbc : c ≤ b) (hsum : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    1 / 3 < (2 * a * b + c ^ 2) ^ 2 ∨ 1 / 3 < (a ^ 2 + 2 * b * c) ^ 2 := by
  by_contra h
  push Not at h
  have hA : (2 * a * b + c ^ 2) ^ 2 ≤ 1 / 3 := h.1
  have hB : (a ^ 2 + 2 * b * c) ^ 2 ≤ 1 / 3 := h.2
  have ha2_ge : 1 / 3 ≤ a ^ 2 := by nlinarith
  have ha4_le : (a ^ 2) ^ 2 ≤ 1 / 3 := by
    have h1 : a ^ 2 ≤ a ^ 2 + 2 * b * c := by nlinarith
    nlinarith
  have ha2_le : a ^ 2 ≤ 3 / 5 := by nlinarith
  have hb2_ge : (1 - a ^ 2) / 2 ≤ b ^ 2 := by nlinarith
  have hA_ge : 2 * a ^ 2 * (1 - a ^ 2) ≤ (2 * a * b + c ^ 2) ^ 2 := by
    have h1 : 4 * a ^ 2 * b ^ 2 ≤ (2 * a * b + c ^ 2) ^ 2 := by
      have : 0 ≤ 2 * a * b := by positivity
      nlinarith
    nlinarith
  have hpoly : 4 / 9 ≤ 2 * a ^ 2 * (1 - a ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2_ge) (sub_nonneg.mpr ha2_le)]
  linarith

private theorem realFrame_exists_max (f : RealFrameFunction) :
    ∃ p : Vec3, ‖p‖ = 1 ∧ ∀ v : Vec3, ‖v‖ = 1 → f.toFun v ≤ f.toFun p := by
  let h := realFrame_subFrom f f.weight (fun _ hv => realFrame_le_weight f hv)
  obtain ⟨p, hp, hmin⟩ := realFrame_exists_min h
  refine ⟨p, hp, fun v hv => ?_⟩
  have := hmin v hv
  change f.weight - f.toFun p ≤ f.weight - f.toFun v at this
  linarith

private def rotXFun (v : Vec3) : Vec3 := mkR3 (v 0) (-v 2) (v 1)

private theorem realFrame_rotX_sum_of_max (f : RealFrameFunction) {M : ℝ}
    (hM : ∀ v : Vec3, ‖v‖ = 1 → f.toFun v ≤ M) (hmax : f.toFun e0R3 = M)
    (v : Vec3) (hv : ‖v‖ = 1) :
    f.toFun v + f.toFun (rotXFun v) = 2 * M * (v 0) ^ 2 + (f.weight - M) * ((v 1) ^ 2 + (v 2) ^ 2) := by
  let h := realFrame_subFrom f M hM
  let U := isometryOfTriple norm_e1R3 norm_e2R3 norm_e0R3
    (by rw [inner_R3_eq]; simp [e1R3, e2R3, mkR3_zero, mkR3_one, mkR3_two])
    (by rw [inner_R3_eq]; simp [e1R3, e0R3, mkR3_zero, mkR3_one, mkR3_two])
    (by rw [inner_R3_eq]; simp [e2R3, e0R3, mkR3_zero, mkR3_one, mkR3_two])
  have hU := isometryOfTriple_apply_basis norm_e1R3 norm_e2R3 norm_e0R3
    (by rw [inner_R3_eq]; simp [e1R3, e2R3, mkR3_zero, mkR3_one, mkR3_two])
    (by rw [inner_R3_eq]; simp [e1R3, e0R3, mkR3_zero, mkR3_one, mkR3_two])
    (by rw [inner_R3_eq]; simp [e2R3, e0R3, mkR3_zero, mkR3_one, mkR3_two])
  have hU_apply : ∀ w : Vec3, U w = mkR3 (w 2) (w 0) (w 1) := by
    intro w
    have hw_dec : w = w 0 • e0R3 + w 1 • e1R3 + w 2 • e2R3 := by
      apply WithLp.ofLp_injective 2; funext i
      fin_cases i <;> simp [e0R3, e1R3, e2R3, mkR3]
    conv_lhs => rw [hw_dec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hU.1, hU.2.1, hU.2.2]
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [e0R3, e1R3, e2R3, mkR3]
  let h₁ := realFrame_compIsometry h U
  have hh1_0 : h₁.toFun e2R3 = 0 := by
    change M - f.toFun (U e2R3) = 0; rw [hU.2.2, hmax, sub_self]
  let w : Vec3 := mkR3 (v 1) (v 2) (v 0)
  have hw : ‖w‖ = 1 := by
    rw [norm_eq_one_iff_R3] at hv ⊢
    simp only [w, mkR3_zero, mkR3_one, mkR3_two]; linarith
  have hUw : U w = v := by
    rw [hU_apply]; simp only [w, mkR3_zero, mkR3_one, mkR3_two]; exact (vec3_eta v).symm
  have hUrot : U (rotZFun w) = rotXFun v := by
    rw [hU_apply]; simp only [rotZFun, rotXFun, w, mkR3_zero, mkR3_one, mkR3_two]
  have hsum := realFrame_rotZ_sum_of_zero h₁ hh1_0 w hw
  change (M - f.toFun (U w)) + (M - f.toFun (U (rotZFun w))) =
      (3 * M - f.weight) * ((w 0) ^ 2 + (w 1) ^ 2) at hsum
  rw [hUw, hUrot] at hsum
  simp only [w, mkR3_zero, mkR3_one] at hsum
  have hvsq : (v 1) ^ 2 + (v 2) ^ 2 = 1 - (v 0) ^ 2 := by
    linarith [(norm_eq_one_iff_R3 v).mp hv]
  rw [hvsq] at hsum ⊢
  linarith

private theorem realFrame_diagonal_of_min_max (f : RealFrameFunction) {M : ℝ}
    (hmin0 : f.toFun e2R3 = 0)
    (hM : ∀ v : Vec3, ‖v‖ = 1 → f.toFun v ≤ M)
    (hmax0 : f.toFun e0R3 = M) :
    ∀ v : Vec3, ‖v‖ = 1 → f.toFun v = M * (v 0) ^ 2 + (f.weight - M) * (v 1) ^ 2 := by
  let Δ : Vec3 → ℝ := fun v => f.toFun v - M * (v 0) ^ 2 - (f.weight - M) * (v 1) ^ 2
  have hΔ_rotZ : ∀ v : Vec3, ‖v‖ = 1 → Δ (rotZFun v) = -Δ v := by
    intro v hv
    have hsum := realFrame_rotZ_sum_of_zero f hmin0 v hv
    have hr0 : (rotZFun v) 0 = -v 1 := rfl
    have hr1 : (rotZFun v) 1 = v 0 := rfl
    simp only [Δ, hr0, hr1]
    nlinarith
  have hΔ_rotX : ∀ v : Vec3, ‖v‖ = 1 → Δ (rotXFun v) = -Δ v := by
    intro v hv
    have hsum := realFrame_rotX_sum_of_max f hM hmax0 v hv
    have hr0 : (rotXFun v) 0 = v 0 := rfl
    have hr1 : (rotXFun v) 1 = -v 2 := rfl
    simp only [Δ, hr0, hr1]
    nlinarith
  have hΔ_neg : ∀ v : Vec3, ‖v‖ = 1 → Δ (-v) = Δ v := by
    intro v hv
    simp only [Δ]
    rw [realFrame_map_neg f hv]
    have h0 : (-v) 0 = -(v 0) := rfl
    have h1 : (-v) 1 = -(v 1) := rfl
    rw [h0, h1]; ring
  have hΔ_flipZ : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 x y (-z)) = Δ (mkR3 x y z) := by
    intro x y z hxyz
    have hv : ‖mkR3 x y z‖ = 1 := (norm_eq_one_iff_R3 _).mpr hxyz
    have hrv : ‖rotZFun (mkR3 x y z)‖ = 1 := by
      change ‖rotZEquiv (mkR3 x y z)‖ = 1; rw [LinearIsometryEquiv.norm_map, hv]
    have h1 := hΔ_rotZ (mkR3 x y z) hv
    have h2 := hΔ_rotZ (rotZFun (mkR3 x y z)) hrv
    have hrot2 : rotZFun (rotZFun (mkR3 x y z)) = -mkR3 x y (-z) := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [rotZFun, mkR3]
    have hnv : ‖mkR3 x y (-z)‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [mkR3_zero, mkR3_one, mkR3_two]; nlinarith
    rw [hrot2, hΔ_neg (mkR3 x y (-z)) hnv] at h2
    linarith
  have hΔ_flipX : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 (-x) y z) = Δ (mkR3 x y z) := by
    intro x y z hxyz
    have hv : ‖mkR3 x y z‖ = 1 := (norm_eq_one_iff_R3 _).mpr hxyz
    have hrv : ‖rotXFun (mkR3 x y z)‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [rotXFun, mkR3_zero, mkR3_one, mkR3_two]; nlinarith
    have h1 := hΔ_rotX (mkR3 x y z) hv
    have h2 := hΔ_rotX (rotXFun (mkR3 x y z)) hrv
    have hrot2 : rotXFun (rotXFun (mkR3 x y z)) = -mkR3 (-x) y z := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [rotXFun, mkR3]
    have hnv : ‖mkR3 (-x) y z‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [mkR3_zero, mkR3_one, mkR3_two]; nlinarith
    rw [hrot2, hΔ_neg (mkR3 (-x) y z) hnv] at h2
    linarith
  have hΔ_flipY : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 x (-y) z) = Δ (mkR3 x y z) := by
    intro x y z hxyz
    have h1 := hΔ_flipX x (-y) z (by nlinarith)
    have h2 := hΔ_flipZ (-x) (-y) z (by nlinarith)
    have hneg : mkR3 (-x) (-y) (-z) = -mkR3 x y z := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [mkR3]
    rw [hneg, hΔ_neg (mkR3 x y z) ((norm_eq_one_iff_R3 _).mpr hxyz)] at h2
    linarith
  have hΔ_abs : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 |x| |y| |z|) = Δ (mkR3 x y z) := by
    intro x y z hxyz
    have h1 : Δ (mkR3 |x| y z) = Δ (mkR3 x y z) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]; exact hΔ_flipX x y z hxyz
    have h2 : Δ (mkR3 |x| |y| z) = Δ (mkR3 |x| y z) := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg hy]; exact hΔ_flipY |x| y z (by rw [sq_abs]; exact hxyz)
    have h3 : Δ (mkR3 |x| |y| |z|) = Δ (mkR3 |x| |y| z) := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz]; exact hΔ_flipZ |x| |y| z (by rw [sq_abs, sq_abs]; exact hxyz)
    linarith
  have hΔ_swapXY : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 y x z) = -Δ (mkR3 x y z) := by
    intro x y z hxyz
    have h1 := hΔ_rotZ (mkR3 x y z) ((norm_eq_one_iff_R3 _).mpr hxyz)
    have h2 := hΔ_flipX y x z (by linarith)
    change Δ (mkR3 (-y) x z) = -Δ (mkR3 x y z) at h1
    linarith
  have hΔ_swapYZ : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Δ (mkR3 x z y) = -Δ (mkR3 x y z) := by
    intro x y z hxyz
    have h1 := hΔ_rotX (mkR3 x y z) ((norm_eq_one_iff_R3 _).mpr hxyz)
    have h2 := hΔ_flipY x z y (by linarith)
    change Δ (mkR3 x (-z) y) = -Δ (mkR3 x y z) at h1
    linarith
  have hΔ_basis_sum : ∀ b : OrthonormalBasis (Fin 3) ℝ Vec3, ∑ i : Fin 3, Δ (b i) = 0 := by
    intro b
    have hsum_sq : ∀ k : Fin 3, ∑ i : Fin 3, (b i k) ^ 2 = 1 := fun k => by
      have h1 := b.sum_sq_inner_right (EuclideanSpace.single k (1 : ℝ))
      have hnorm : ‖(EuclideanSpace.single k (1 : ℝ) : Vec3)‖ ^ 2 = 1 := by
        rw [norm_sq_R3_eq]
        fin_cases k <;> simp [EuclideanSpace.single]
      rw [hnorm] at h1
      have hin : ∀ i : Fin 3, inner ℝ (b i) (EuclideanSpace.single k (1 : ℝ)) = b i k := fun i => by
        rw [EuclideanSpace.inner_single_right]; simp
      simp_rw [hin] at h1
      exact h1
    simp only [Δ, Finset.sum_sub_distrib, ← Finset.mul_sum, f.basis_sum b, hsum_sq 0, hsum_sq 1]
    ring
  have hMnn : 0 ≤ M := by
    have := hM e2R3 norm_e2R3; linarith
  have hWM_nn : 0 ≤ f.weight - M := by
    have hsum := realFrame_sum_triple f norm_e0R3 norm_e1R3 norm_e2R3
      (by rw [inner_R3_eq]; simp [e0R3, e1R3, mkR3_zero, mkR3_one, mkR3_two])
      (by rw [inner_R3_eq]; simp [e0R3, e2R3, mkR3_zero, mkR3_one, mkR3_two])
      (by rw [inner_R3_eq]; simp [e1R3, e2R3, mkR3_zero, mkR3_one, mkR3_two])
    rw [hmax0, hmin0] at hsum
    linarith [f.nonneg e1R3 norm_e1R3]
  have hΔ_bdd_below : ∀ v : Vec3, ‖v‖ = 1 → -f.weight ≤ Δ v := by
    intro v hv
    have hvsq := (norm_eq_one_iff_R3 v).mp hv
    have hfnn := f.nonneg v hv
    have h1 : M * (v 0) ^ 2 + (f.weight - M) * (v 1) ^ 2 ≤ f.weight := by
      have hle : M ≤ f.weight := by linarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    simp only [Δ]; linarith
  let F_shift : RealFrameFunction :=
    { toFun := fun v => Δ v + f.weight
      weight := 3 * f.weight
      nonneg := fun v hv => by linarith [hΔ_bdd_below v hv]
      basis_sum := fun b => by
        rw [Finset.sum_add_distrib, hΔ_basis_sum b, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_ofNat, zero_add] }
  obtain ⟨p, hp, hp_min⟩ := realFrame_exists_min F_shift
  let δ := -Δ p
  have hΔ_ge : ∀ v : Vec3, ‖v‖ = 1 → -δ ≤ Δ v := fun v hv => by
    have := hp_min v hv
    change Δ p + f.weight ≤ Δ v + f.weight at this
    linarith
  have hΔ_le : ∀ v : Vec3, ‖v‖ = 1 → Δ v ≤ δ := fun v hv => by
    have hrv : ‖rotZFun v‖ = 1 := by
      change ‖rotZEquiv v‖ = 1; rw [LinearIsometryEquiv.norm_map, hv]
    have h1 := hΔ_ge (rotZFun v) hrv
    rw [hΔ_rotZ v hv] at h1
    linarith
  have hδ_nn : 0 ≤ δ := by
    have h1 := hΔ_ge e2R3 norm_e2R3
    have h2 : Δ e2R3 = 0 := by
      have he0 : e2R3 0 = 0 := rfl
      have he1 : e2R3 1 = 0 := rfl
      simp only [Δ, he0, he1, hmin0]; ring
    linarith
  have hδ_zero : δ = 0 := by
    by_contra hne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hne)
    have hpsq : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1 := (norm_eq_one_iff_R3 p).mp hp
    have hp_abs : Δ (mkR3 |p 0| |p 1| |p 2|) = -δ := by
      rw [hΔ_abs (p 0) (p 1) (p 2) hpsq, ← vec3_eta p]
      simp only [δ, neg_neg]
    have hsort : ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ b ≤ a ∧ c ≤ b ∧
        a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ (Δ (mkR3 a b c) = -δ ∨ Δ (mkR3 a b c) = δ) := by
      let x := |p 0|
      let y := |p 1|
      let z := |p 2|
      have hx : 0 ≤ x := abs_nonneg _
      have hy : 0 ≤ y := abs_nonneg _
      have hz : 0 ≤ z := abs_nonneg _
      have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
        simp only [x, y, z, sq_abs]; exact hpsq
      have h0 : Δ (mkR3 x y z) = -δ := hp_abs
      have hxy : Δ (mkR3 y x z) = δ := by rw [hΔ_swapXY x y z hxyz, h0]; ring
      have hyz : Δ (mkR3 x z y) = δ := by rw [hΔ_swapYZ x y z hxyz, h0]; ring
      have hxyz' : Δ (mkR3 y z x) = -δ := by
        rw [hΔ_swapYZ y x z (by linarith), hxy]
      have hzxy : Δ (mkR3 z x y) = -δ := by
        rw [hΔ_swapXY x z y (by linarith), hyz]
      have hzyx : Δ (mkR3 z y x) = δ := by
        rw [hΔ_swapXY y z x (by linarith), hxyz']; ring
      by_cases h1 : y ≤ x
      · by_cases h2 : z ≤ y
        · exact ⟨x, y, z, hx, hy, hz, h1, h2, hxyz, Or.inl h0⟩
        · by_cases h3 : z ≤ x
          · exact ⟨x, z, y, hx, hz, hy, h3, le_of_not_ge h2, by linarith, Or.inr hyz⟩
          · exact ⟨z, x, y, hz, hx, hy, le_of_not_ge h3, h1, by linarith, Or.inl hzxy⟩
      · by_cases h2 : z ≤ x
        · exact ⟨y, x, z, hy, hx, hz, le_of_not_ge h1, h2, by linarith, Or.inr hxy⟩
        · by_cases h3 : z ≤ y
          · exact ⟨y, z, x, hy, hz, hx, h3, le_of_not_ge h2, by linarith, Or.inl hxyz'⟩
          · exact ⟨z, y, x, hz, hy, hx, le_of_not_ge h3, le_of_not_ge h1, by linarith, Or.inr hzyx⟩
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, habc, hval⟩ := hsort
    let s : ℝ := if Δ (mkR3 a b c) = -δ then 1 else -1
    have hs_eq : s * Δ (mkR3 a b c) = -δ := by
      rcases hval with h | h
      · simp only [s, h, ↓reduceIte, one_mul]
      · simp only [s, h]
        split_ifs with heq
        · linarith
        · ring
    let G : RealFrameFunction :=
      { toFun := fun v => s * Δ v + δ
        weight := 3 * δ
        nonneg := fun v hv => by
          simp only [s]; split_ifs
          · linarith [hΔ_ge v hv]
          · linarith [hΔ_le v hv]
        basis_sum := fun b => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hΔ_basis_sum b, mul_zero, zero_add,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, Nat.cast_ofNat] }
    let q0 : Vec3 := mkR3 a b c
    let qA : Vec3 := mkR3 b a c
    let qB : Vec3 := mkR3 a c b
    have hq0 : ‖q0‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [q0, mkR3_zero, mkR3_one, mkR3_two]; exact habc
    have hqA : ‖qA‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [qA, mkR3_zero, mkR3_one, mkR3_two]; linarith
    have hqB : ‖qB‖ = 1 := by
      rw [norm_eq_one_iff_R3]; simp only [qB, mkR3_zero, mkR3_one, mkR3_two]; linarith
    have hGq0 : G.toFun q0 = 0 := by change s * Δ q0 + δ = 0; linarith
    have hGqA : G.toFun qA = 2 * δ := by
      change s * Δ (mkR3 b a c) + δ = 2 * δ
      rw [hΔ_swapXY a b c habc]; linarith
    have hGqB : G.toFun qB = 2 * δ := by
      change s * Δ (mkR3 a c b) + δ = 2 * δ
      rw [hΔ_swapYZ a b c habc]; linarith
    have hbA := realFrame_rot_any_sum_of_zero G hq0 hGq0 qA hqA
    have hbB := realFrame_rot_any_sum_of_zero G hq0 hGq0 qB hqB
    rw [hGqA] at hbA
    rw [hGqB] at hbB
    have hinA : inner ℝ qA q0 = 2 * a * b + c ^ 2 := by
      rw [inner_R3_eq]; simp only [qA, q0, mkR3_zero, mkR3_one, mkR3_two]; ring
    have hinB : inner ℝ qB q0 = a ^ 2 + 2 * b * c := by
      rw [inner_R3_eq]; simp only [qB, q0, mkR3_zero, mkR3_one, mkR3_two]; ring
    rw [hinA] at hbA
    rw [hinB] at hbB
    change 2 * δ ≤ 3 * δ * (1 - (2 * a * b + c ^ 2) ^ 2) at hbA
    change 2 * δ ≤ 3 * δ * (1 - (a ^ 2 + 2 * b * c) ^ 2) at hbB
    have hA_le : (2 * a * b + c ^ 2) ^ 2 ≤ 1 / 3 := by nlinarith
    have hB_le : (a ^ 2 + 2 * b * c) ^ 2 ≤ 1 / 3 := by nlinarith
    rcases sorted_simplex_bound ha hb hc hab hbc habc with h1 | h2 <;> linarith
  intro v hv
  have h1 := hΔ_ge v hv
  have h2 := hΔ_le v hv
  rw [hδ_zero, neg_zero] at h1
  rw [hδ_zero] at h2
  have hΔv : Δ v = 0 := le_antisymm h2 h1
  simp only [Δ] at hΔv
  linarith

theorem gleason_real3 (f : RealFrameFunction) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ dotProduct v.ofLp (T *ᵥ v.ofLp)) ∧
      T.trace = f.weight ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
        f.toFun v = dotProduct v.ofLp (T *ᵥ v.ofLp) := by
  obtain ⟨e₃, he3, he3_min⟩ := realFrame_exists_min f
  let m := f.toFun e₃
  let f₀ := realFrame_shiftSub f m he3_min
  have hf0_e3 : f₀.toFun e₃ = 0 := sub_self m
  obtain ⟨p, hp, hp_max⟩ := realFrame_exists_max f₀
  let M := f₀.toFun p
  have hex_e1 : ∃ e₁ : Vec3, ‖e₁‖ = 1 ∧ inner ℝ e₃ e₁ = 0 ∧ f₀.toFun e₁ = M := by
    by_cases hpar : inner ℝ p e₃ = 1 ∨ inner ℝ p e₃ = -1
    · have hp_eq : p = e₃ ∨ p = -e₃ := by
        rcases hpar with h1 | h1
        · left
          have h0 : ‖p - e₃‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hp, he3, h1]; ring
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        · right
          have h0 : ‖p + e₃‖ ^ 2 = 0 := by rw [norm_add_sq_real, hp, he3, h1]; ring
          exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have hM0 : M = 0 := by
        rcases hp_eq with rfl | rfl
        · exact hf0_e3
        · change f₀.toFun (-e₃) = 0; rw [realFrame_map_neg f₀ he3, hf0_e3]
      obtain ⟨u, hu, he3u⟩ := exists_ortho_unit_R3 e₃
      refine ⟨u, hu, he3u, le_antisymm ?_ ?_⟩
      · have := hp_max u hu; exact this
      · have := f₀.nonneg u hu; linarith
    · have hc_abs : (inner ℝ p e₃) ^ 2 < 1 := by
        have hcs : |inner ℝ p e₃| ≤ 1 := by
          have := abs_real_inner_le_norm p e₃; rwa [hp, he3, mul_one] at this
        have hle1 : (inner ℝ p e₃) ^ 2 ≤ 1 := by
          have h1 := (abs_le.mp hcs).1
          have h2 := (abs_le.mp hcs).2
          nlinarith
        refine lt_of_le_of_ne hle1 fun heq => hpar (sq_eq_one_iff.mp heq)
      let c := inner ℝ p e₃
      let s := Real.sqrt (1 - c ^ 2)
      have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hssq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
      let e₁ : Vec3 := s⁻¹ • (p - c • e₃)
      have he1 : ‖e₁‖ = 1 := by
        have hsq : ‖p - c • e₃‖ ^ 2 = s ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hp, he3]
          simp only [c, mul_one, sq_abs]
          linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
        have hnorm : ‖p - c • e₃‖ = s := by nlinarith [norm_nonneg (p - c • e₃)]
        rw [hnorm, inv_mul_cancel₀ hs.ne']
      have he31 : inner ℝ e₃ e₁ = 0 := by
        simp only [e₁, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he3,
          real_inner_comm e₃ p, c]
        ring
      let w : Vec3 := crossR3 e₃ e₁
      have hw : ‖w‖ = 1 := norm_crossR3_of_ortho he3 he1 he31
      have hpw : inner ℝ p w = 0 := by
        have hp_dec : p = c • e₃ + s • e₁ := by
          simp only [e₁, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
        rw [hp_dec, inner_add_left, inner_smul_left, inner_smul_left,
          inner_left_crossR3 e₃ e₁, inner_right_crossR3 e₃ e₁]
        simp
      let p' : Vec3 := crossR3 w p
      have hp' : ‖p'‖ = 1 := norm_crossR3_of_ortho hw hp (by rw [real_inner_comm]; exact hpw)
      have h1 := realFrame_sum_triple f₀ he3 he1 hw he31
        (inner_left_crossR3 e₃ e₁) (inner_right_crossR3 e₃ e₁)
      have h2 := realFrame_sum_triple f₀ hp hp' hw
        (inner_right_crossR3 w p)
        hpw (by rw [real_inner_comm]; exact inner_left_crossR3 w p)
      rw [hf0_e3] at h1
      have hleM : f₀.toFun e₁ ≤ M := hp_max e₁ he1
      have hp'nn : 0 ≤ f₀.toFun p' := f₀.nonneg p' hp'
      exact ⟨e₁, he1, he31, by linarith⟩
  obtain ⟨e₁, he1, he31, hf0_e1⟩ := hex_e1
  let e₂ := crossR3 e₃ e₁
  have he2 : ‖e₂‖ = 1 := norm_crossR3_of_ortho he3 he1 he31
  let U := isometryOfTriple he1 he2 he3
    (inner_right_crossR3 e₃ e₁)
    (by rw [real_inner_comm]; exact he31)
    (by rw [real_inner_comm]; exact inner_left_crossR3 e₃ e₁)
  have hU := isometryOfTriple_apply_basis he1 he2 he3
    (inner_right_crossR3 e₃ e₁)
    (by rw [real_inner_comm]; exact he31)
    (by rw [real_inner_comm]; exact inner_left_crossR3 e₃ e₁)
  let g := realFrame_compIsometry f₀ U
  have hg_e2 : g.toFun e2R3 = 0 := by change f₀.toFun (U e2R3) = 0; rw [hU.2.2, hf0_e3]
  have hg_e0 : g.toFun e0R3 = M := by change f₀.toFun (U e0R3) = M; rw [hU.1, hf0_e1]
  have hg_le : ∀ v : Vec3, ‖v‖ = 1 → g.toFun v ≤ M := fun v hv =>
    hp_max (U v) (by rw [LinearIsometryEquiv.norm_map, hv])
  have hdiag := realFrame_diagonal_of_min_max g hg_e2 hg_le hg_e0
  let lam0 : ℝ := M + m
  let lam1 : ℝ := f₀.weight - M + m
  let lam2 : ℝ := m
  have hlam0_nn : 0 ≤ lam0 := by
    have : f.toFun e₁ = lam0 := by
      have : f.toFun e₁ - m = M := hf0_e1
      linarith
    rw [← this]; exact f.nonneg e₁ he1
  have hlam1_nn : 0 ≤ lam1 := by
    have hsum := realFrame_sum_triple f₀ he1 he2 he3
      (inner_right_crossR3 e₃ e₁)
      (by rw [real_inner_comm]; exact he31)
      (by rw [real_inner_comm]; exact inner_left_crossR3 e₃ e₁)
    rw [hf0_e1, hf0_e3] at hsum
    have : f.toFun e₂ = lam1 := by
      have h1 : f.toFun e₂ - m = f₀.toFun e₂ := rfl
      linarith
    rw [← this]; exact f.nonneg e₂ he2
  have hlam2_nn : 0 ≤ lam2 := f.nonneg e₃ he3
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => lam0 * e₁ i * e₁ j + lam1 * e₂ i * e₂ j + lam2 * e₃ i * e₃ j
  have hTsymm : T.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, T, Matrix.of_apply]
    ring
  have hTquad : ∀ v : Vec3, dotProduct v.ofLp (T *ᵥ v.ofLp) =
      lam0 * (inner ℝ v e₁) ^ 2 + lam1 * (inner ℝ v e₂) ^ 2 + lam2 * (inner ℝ v e₃) ^ 2 := by
    intro v
    simp only [dotProduct, Matrix.mulVec, T, Matrix.of_apply, Fin.sum_univ_three, inner_R3_eq]
    ring
  refine ⟨T, hTsymm, fun v => ?_, ?_, fun v hv => ?_⟩
  · rw [hTquad v]
    positivity
  · simp only [Matrix.trace, Matrix.diag, T, Matrix.of_apply, Fin.sum_univ_three]
    have h1 := (norm_eq_one_iff_R3 e₁).mp he1
    have h2 := (norm_eq_one_iff_R3 e₂).mp he2
    have h3 := (norm_eq_one_iff_R3 e₃).mp he3
    have hW0 : f₀.weight = f.weight - 3 * m := rfl
    nlinarith
  · rw [hTquad v]
    let w := U.symm v
    have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hv]
    have hgv := hdiag w hw
    have hw0 : w 0 = inner ℝ v e₁ := by
      have h1 : inner ℝ w e0R3 = w 0 := by
        rw [inner_R3_eq]; simp [e0R3, mkR3_zero, mkR3_one, mkR3_two]
      rw [← h1, ← U.inner_map_map w e0R3, hU.1, LinearIsometryEquiv.apply_symm_apply]
    have hw1 : w 1 = inner ℝ v e₂ := by
      have h1 : inner ℝ w e1R3 = w 1 := by
        rw [inner_R3_eq]; simp [e1R3, mkR3_zero, mkR3_one, mkR3_two]
      rw [← h1, ← U.inner_map_map w e1R3, hU.2.1, LinearIsometryEquiv.apply_symm_apply]
    have hw2 : w 2 = inner ℝ v e₃ := by
      have h1 : inner ℝ w e2R3 = w 2 := by
        rw [inner_R3_eq]; simp [e2R3, mkR3_zero, mkR3_one, mkR3_two]
      rw [← h1, ← U.inner_map_map w e2R3, hU.2.2, LinearIsometryEquiv.apply_symm_apply]
    have hgw : g.toFun w = f.toFun v - m := by
      change f.toFun (U (U.symm v)) - m = _; rw [LinearIsometryEquiv.apply_symm_apply]
    have hwsq := (norm_eq_one_iff_R3 w).mp hw
    rw [hw0, hw1, hw2] at hwsq
    rw [hgw, hw0, hw1] at hgv
    change f.toFun v - m = M * (inner ℝ v e₁) ^ 2 + (f₀.weight - M) * (inner ℝ v e₂) ^ 2 at hgv
    nlinarith

end Real3CookeKeaneMoran

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ComplexFrameFunction (d : Type*) [Fintype d] [DecidableEq d] where
  toFun : EuclideanSpace ℂ d → ℝ
  weight : ℝ
  nonneg : ∀ v : EuclideanSpace ℂ d, ‖v‖ = 1 → 0 ≤ toFun v
  basis_sum : ∀ b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d),
    ∑ i : d, toFun (b i) = weight

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Projector (d : Type*) [Fintype d] [DecidableEq d] where
  val : HermitianMat d ℂ
  idemp : val ^ 2 = val

private theorem inner_C_eq_star_dotProduct {d : Type*} [Fintype d]
    (x y : EuclideanSpace ℂ d) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun _ _ => by ring

private theorem norm_sq_ofReal_eq_inner_C {d : Type*} [Fintype d]
    (x : EuclideanSpace ℂ d) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
  rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl

private theorem single_ofLp_apply {d : Type*} [Fintype d] [DecidableEq d]
    (i j : d) (a : ℂ) :
    (EuclideanSpace.single i a : EuclideanSpace ℂ d).ofLp j = if j = i then a else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem norm_single_one {d : Type*} [Fintype d] [DecidableEq d] (i : d) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ d)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ d)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : d, ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ d).ofLp j‖ ^ 2 =
        if j = i then 1 else 0 := fun j => by
      rw [single_ofLp_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ d)]

private theorem inner_single_one {d : Type*} [Fintype d] [DecidableEq d] (i j : d) :
    inner ℂ (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ d)
      (EuclideanSpace.single j (1 : ℂ)) = if i = j then 1 else 0 := by
  rw [inner_C_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, single_ofLp_apply]
  have hterm : ∀ k : d, star (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
      if k = i then (if i = j then 1 else 0) else 0 := fun k => by
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  simp_rw [hterm]
  simp

namespace Projector

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem ext {P₁ P₂ : Projector d} (h : P₁.val = P₂.val) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

def zero : Projector d where
  val := 0
  idemp := by apply HermitianMat.ext; simp

def one : Projector d where
  val := 1
  idemp := by apply HermitianMat.ext; simp

theorem mul_comm_zero {P₁ P₂ : Projector d} (h : P₁.val.mat * P₂.val.mat = 0) :
    P₂.val.mat * P₁.val.mat = 0 := by
  have ht := congrArg Matrix.conjTranspose h
  simpa [Matrix.conjTranspose_mul, P₁.val.H.eq, P₂.val.H.eq] using ht

def add (P₁ P₂ : Projector d) (h : P₁.val.mat * P₂.val.mat = 0) : Projector d where
  val := P₁.val + P₂.val
  idemp := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_add]
    have h1 : P₁.val.mat * P₁.val.mat = P₁.val.mat := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P₁.idemp
    have h2 : P₂.val.mat * P₂.val.mat = P₂.val.mat := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P₂.idemp
    have h21 : P₂.val.mat * P₁.val.mat = 0 := mul_comm_zero h
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h, h21, add_zero, zero_add]

theorem nonneg (P : Projector d) : 0 ≤ P.val := by
  rw [HermitianMat.zero_le_iff]
  have hsq : P.val.matᴴ * P.val.mat = P.val.mat := by
    rw [P.val.H.eq]
    simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P.idemp
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self P.val.mat

theorem le_one (P : Projector d) : P.val ≤ 1 := by
  rw [HermitianMat.le_iff]
  have h1 : P.val.mat * P.val.mat = P.val.mat := by
    simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P.idemp
  have hsq : ((1 : Matrix d d ℂ) - P.val.mat)ᴴ * ((1 : Matrix d d ℂ) - P.val.mat) =
      (1 : Matrix d d ℂ) - P.val.mat := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P.val.H.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1]
    abel
  change ((1 : Matrix d d ℂ) - P.val.mat).PosSemidef
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def toEffect (P : Projector d) : Effect d where
  val := P.val
  nonneg := P.nonneg
  le_one := P.le_one

def rankOne (v : EuclideanSpace ℂ d) (hv : ‖v‖ = 1) : Projector d where
  val := ⟨Matrix.vecMulVec v.ofLp (star v.ofLp),
    (Matrix.PosSemidef.outer_self_conj v.ofLp).isHermitian⟩
  idemp := by
    apply HermitianMat.ext
    change Matrix.vecMulVec v.ofLp (star v.ofLp) ^ 2 = Matrix.vecMulVec v.ofLp (star v.ofLp)
    rw [sq]
    have hdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      rw [← inner_C_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hv]
      simp
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc ∑ k : d, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j))
      _ = v.ofLp i * (∑ k : d, star (v.ofLp k) * v.ofLp k) * star (v.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = v.ofLp i * (star v.ofLp ⬝ᵥ v.ofLp) * star (v.ofLp j) := rfl
      _ = v.ofLp i * star (v.ofLp j) := by rw [hdot, mul_one]

theorem rankOne_mul_eq_zero {u v : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℂ u v = 0) :
    (rankOne u hu).val.mat * (rankOne v hv).val.mat = 0 := by
  have hdot : star u.ofLp ⬝ᵥ v.ofLp = 0 := by
    rw [← inner_C_eq_star_dotProduct]; exact huv
  ext i j
  simp only [rankOne, HermitianMat.mat_mk, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.zero_apply]
  calc ∑ k : d, u.ofLp i * star (u.ofLp k) * (v.ofLp k * star (v.ofLp j))
    _ = u.ofLp i * (∑ k : d, star (u.ofLp k) * v.ofLp k) * star (v.ofLp j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = u.ofLp i * (star u.ofLp ⬝ᵥ v.ofLp) * star (v.ofLp j) := rfl
    _ = 0 := by rw [hdot, mul_zero, zero_mul]

end Projector

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ProjectionMeasure (d : Type*) [Fintype d] [DecidableEq d] where
  toFun : Projector d → ℝ
  nonneg : ∀ P : Projector d, 0 ≤ toFun P
  map_one : toFun Projector.one = 1
  map_add : ∀ (P₁ P₂ : Projector d) (h : P₁.val.mat * P₂.val.mat = 0),
    toFun (Projector.add P₁ P₂ h) = toFun P₁ + toFun P₂

namespace ProjectionMeasure

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem ext {μ₁ μ₂ : ProjectionMeasure d} (h : ∀ P : Projector d, μ₁.toFun P = μ₂.toFun P) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  funext P
  exact h P

end ProjectionMeasure

def bornProjectionMeasure {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ProjectionMeasure d where
  toFun P := (ρ.M.mat * P.val.mat).trace.re
  nonneg P := HermitianMat.inner_ge_zero ρ.nonneg P.nonneg
  map_one := by
    change (ρ.M.mat * (1 : Matrix d d ℂ)).trace.re = 1
    rw [Matrix.mul_one]
    exact ρ.tr
  map_add P₁ P₂ h := by
    change (ρ.M.mat * (P₁.val.mat + P₂.val.mat)).trace.re =
      (ρ.M.mat * P₁.val.mat).trace.re + (ρ.M.mat * P₂.val.mat).trace.re
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

section ComplexLift

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem exists_three_distinct (hd : 3 ≤ Fintype.card d) :
    ∃ k₀ k₁ k₂ : d, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ := by
  let e := Fintype.equivFin d
  refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · intro h; have := e.symm.injective h; simp at this
  · intro h; have := e.symm.injective h; simp at this
  · intro h; have := e.symm.injective h; simp at this

private theorem exists_onb_extending_one (hd : 1 ≤ Fintype.card d)
    {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) :
    ∃ (k₀ : d) (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)), b k₀ = u := by
  let e := Fintype.equivFin d
  let k₀ : d := e.symm ⟨0, by omega⟩
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  let v : d → EuclideanSpace ℂ d := fun _ => u
  have horth : Orthonormal ℂ (({k₀} : Set d).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp only [Set.domRestrict_apply, v, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu]
    simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  exact ⟨k₀, b, hb k₀ (Set.mem_singleton k₀)⟩

private theorem exists_onb_extending_two (hd : 2 ≤ Fintype.card d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0) :
    ∃ (k₀ k₁ : d) (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)),
      k₀ ≠ k₁ ∧ b k₀ = u₀ ∧ b k₁ = u₁ := by
  let e := Fintype.equivFin d
  let k₀ : d := e.symm ⟨0, by omega⟩
  let k₁ : d := e.symm ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := fun h => by have := e.symm.injective h; simp at this
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  let v : d → EuclideanSpace ℂ d := fun i => if i = k₀ then u₀ else u₁
  have horth : Orthonormal ℂ (({k₀, k₁} : Set d).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu0]; simp
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, Subtype.mk.injEq, hk01]; exact h01
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, Subtype.mk.injEq]
      rw [← inner_conj_symm, h01, map_zero]
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, inner_self_eq_norm_sq_to_K, hu1]; simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  exact ⟨k₀, k₁, b, hk01, by simpa [v] using hb k₀ (Or.inl rfl),
    by simpa [v, hk01.symm] using hb k₁ (Or.inr rfl)⟩

private theorem exists_onb_extending_three (hd : 3 ≤ Fintype.card d)
    {u₀ u₁ u₂ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (hu2 : ‖u₂‖ = 1)
    (h01 : inner ℂ u₀ u₁ = 0) (h02 : inner ℂ u₀ u₂ = 0) (h12 : inner ℂ u₁ u₂ = 0) :
    ∃ (k₀ k₁ k₂ : d) (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)),
      k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ b k₀ = u₀ ∧ b k₁ = u₁ ∧ b k₂ = u₂ := by
  obtain ⟨k₀, k₁, k₂, hk01, hk02, hk12⟩ := exists_three_distinct hd
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  let v : d → EuclideanSpace ℂ d := fun i => if i = k₀ then u₀ else if i = k₁ then u₁ else u₂
  have horth : Orthonormal ℂ (({k₀, k₁, k₂} : Set d).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu0]; simp
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, Subtype.mk.injEq, hk01]; exact h01
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk02.symm, hk12.symm, Subtype.mk.injEq, hk02]; exact h02
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, Subtype.mk.injEq]
      rw [← inner_conj_symm, h01, map_zero]
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, inner_self_eq_norm_sq_to_K, hu1]; simp
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, hk02.symm, hk12.symm, Subtype.mk.injEq, hk12]
      exact h12
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk02.symm, hk12.symm, Subtype.mk.injEq]
      rw [← inner_conj_symm, h02, map_zero]
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk01.symm, hk02.symm, hk12.symm, Subtype.mk.injEq]
      rw [← inner_conj_symm, h12, map_zero]
    · simp only [Set.domRestrict_apply, v, ↓reduceIte, hk02.symm, hk12.symm, inner_self_eq_norm_sq_to_K, hu2]; simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  exact ⟨k₀, k₁, k₂, b, hk01, hk02, hk12,
    by simpa [v] using hb k₀ (Or.inl rfl),
    by simpa [v, hk01.symm] using hb k₁ (Or.inr (Or.inl rfl)),
    by simpa [v, hk02.symm, hk12.symm] using hb k₂ (Or.inr (Or.inr rfl))⟩

private theorem complexFrame_phase_invariant (hd : 1 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {v : EuclideanSpace ℂ d} (hv : ‖v‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    f.toFun (ζ • v) = f.toFun v := by
  obtain ⟨k₀, b, hbk0⟩ := exists_onb_extending_one hd hv
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  let w : d → EuclideanSpace ℂ d := fun i => if i = k₀ then ζ • v else b i
  have horth : Orthonormal ℂ ((Set.univ : Set d).domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, _⟩ ⟨j, _⟩
    simp only [Set.domRestrict_apply, w, Subtype.mk.injEq]
    by_cases hi : i = k₀ <;> by_cases hj : j = k₀
    · subst hi; subst hj
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, norm_smul, hζ, hv, mul_one]; simp
    · subst hi
      simp only [↓reduceIte, hj, Ne.symm hj, inner_smul_left, ← hbk0, b.orthonormal.2 (Ne.symm hj), mul_zero]
    · subst hj
      simp only [hi, ↓reduceIte, inner_smul_right, ← hbk0, b.orthonormal.2 hi, mul_zero]
    · simp only [hi, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · simp only [hij, ↓reduceIte, b.orthonormal.2 hij]
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hsum1 := f.basis_sum b
  have hsum2 := f.basis_sum b'
  have hsplit1 : ∑ i : d, f.toFun (b i) = f.toFun (b k₀) + ∑ i ∈ Finset.univ.erase k₀, f.toFun (b i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
  have hsplit2 : ∑ i : d, f.toFun (b' i) = f.toFun (b' k₀) + ∑ i ∈ Finset.univ.erase k₀, f.toFun (b' i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
  have hrest : ∑ i ∈ Finset.univ.erase k₀, f.toFun (b' i) =
      ∑ i ∈ Finset.univ.erase k₀, f.toFun (b i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k₀ := Finset.ne_of_mem_erase hi
    rw [hb' i trivial]
    simp only [w, hne, ↓reduceIte]
  have hb'k0 : b' k₀ = ζ • v := by rw [hb' k₀ trivial]; simp only [w, ↓reduceIte]
  rw [hsplit1, hbk0] at hsum1
  rw [hsplit2, hb'k0, hrest] at hsum2
  linarith

private def invSqrt2 : ℝ := 1 / Real.sqrt 2

private theorem complexFrame_real2_cos_sin (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0) :
    ∀ θ : ℝ, f.toFun ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) =
      (Real.cos θ) ^ 2 * f.toFun u₀ + (Real.sin θ) ^ 2 * f.toFun u₁ +
        2 * Real.cos θ * Real.sin θ *
          (f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) - (f.toFun u₀ + f.toFun u₁) / 2) := by
  obtain ⟨k₀, k₁, b₀, hk01, hbk0, hbk1⟩ := exists_onb_extending_two (by omega) hu0 hu1 h01
  obtain ⟨k₂, hk2_ne0, hk2_ne1⟩ : ∃ k₂ : d, k₂ ≠ k₀ ∧ k₂ ≠ k₁ := by
    obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hd
    by_cases ha0 : a ≠ k₀ ∧ a ≠ k₁
    · exact ⟨a, ha0.1, ha0.2⟩
    · by_cases hb0 : b ≠ k₀ ∧ b ≠ k₁
      · exact ⟨b, hb0.1, hb0.2⟩
      · refine ⟨c, ?_, ?_⟩ <;> intro h <;> simp_all
  let u₂ : EuclideanSpace ℂ d := b₀ k₂
  have hu2 : ‖u₂‖ = 1 := b₀.orthonormal.1 k₂
  have h02 : inner ℂ u₀ u₂ = 0 := by rw [← hbk0]; exact b₀.orthonormal.2 hk2_ne0.symm
  have h12 : inner ℂ u₁ u₂ = 0 := by rw [← hbk1]; exact b₀.orthonormal.2 hk2_ne1.symm
  let ι : Vec3 → EuclideanSpace ℂ d := fun x =>
    (x 0 : ℂ) • u₀ + (x 1 : ℂ) • u₁ + (x 2 : ℂ) • u₂
  have hι_inner : ∀ x y : Vec3, inner ℂ (ι x) (ι y) = ((inner ℝ x y : ℝ) : ℂ) := by
    intro x y
    have h10 : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    have h20 : inner ℂ u₂ u₀ = 0 := by rw [← inner_conj_symm, h02, map_zero]
    have h21 : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, h12, map_zero]
    have h00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu0]; simp
    have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; simp
    have h22 : inner ℂ u₂ u₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu2]; simp
    simp only [ι, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h00, h11, h22, h01, h02, h12, h10, h20, h21, Complex.conj_ofReal,
      inner_R3_eq, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hι_norm : ∀ x : Vec3, ‖ι x‖ = ‖x‖ := by
    intro x
    have hsq : ‖ι x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ((‖ι x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (ι x) (ι x) :=
        norm_sq_ofReal_eq_inner_C (ι x)
      rw [hι_inner x x, real_inner_self_eq_norm_sq] at h1
      exact Complex.ofReal_injective h1
    nlinarith [norm_nonneg (ι x), norm_nonneg x]
  have hι_ortho_rest : ∀ x : Vec3, ∀ j : d, j ≠ k₀ → j ≠ k₁ → j ≠ k₂ →
      inner ℂ (ι x) (b₀ j) = 0 := by
    intro x j hj0 hj1 hj2
    simp only [ι, inner_add_left, inner_smul_left, ← hbk0, ← hbk1]
    rw [b₀.orthonormal.2 hj0.symm, b₀.orthonormal.2 hj1.symm, b₀.orthonormal.2 hj2.symm]
    simp
  let fR : RealFrameFunction :=
    { toFun := fun x => f.toFun (ι x)
      weight := f.toFun u₀ + f.toFun u₁ + f.toFun u₂
      nonneg := fun x hx => f.nonneg (ι x) (by rw [hι_norm x, hx])
      basis_sum := fun a => by
        have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
        let idx : d → Option (Fin 3) := fun i =>
          if i = k₀ then some 0 else if i = k₁ then some 1 else if i = k₂ then some 2 else none
        have hidx_none : ∀ i : d, idx i = none → i ≠ k₀ ∧ i ≠ k₁ ∧ i ≠ k₂ := by
          intro i h
          refine ⟨fun h0 => by simp [idx, h0] at h,
            fun h1 => by simp [idx, h1, hk01.symm] at h,
            fun h2 => by simp [idx, h2, hk2_ne0, hk2_ne1] at h⟩
        have hidx_val : ∀ (i : d) (m : Fin 3), idx i = some m →
            i = (if m = 0 then k₀ else if m = 1 then k₁ else k₂) := by
          intro i m h
          dsimp only [idx] at h
          by_cases h0 : i = k₀
          · simp only [h0, ↓reduceIte] at h; injection h with hm; subst hm; simp [h0]
          · simp only [h0, ↓reduceIte] at h
            by_cases h1 : i = k₁
            · simp only [h1, ↓reduceIte] at h; injection h with hm; subst hm; simp [h1]
            · simp only [h1, ↓reduceIte] at h
              by_cases h2 : i = k₂
              · simp only [h2, ↓reduceIte] at h; injection h with hm; subst hm; simp [h2]
              · simp only [h2, ↓reduceIte] at h; cases h
        let w : d → EuclideanSpace ℂ d := fun i =>
          match idx i with
          | some m => ι (a m)
          | none => b₀ i
        have horth : Orthonormal ℂ ((Set.univ : Set d).domRestrict w) := by
          rw [orthonormal_iff_ite]
          intro ⟨i, _⟩ ⟨j, _⟩
          simp only [Set.domRestrict_apply, w, Subtype.mk.injEq]
          cases hi : idx i with
          | some m =>
            cases hj : idx j with
            | some n =>
              have hiff : i = j ↔ m = n := by
                constructor
                · intro heq; subst heq; rw [hi] at hj; exact Option.some.inj hj
                · intro heq; subst heq; rw [hidx_val i m hi, hidx_val j m hj]
              rw [hι_inner]
              by_cases hmn : m = n
              · subst hmn
                simp only [hiff.mpr rfl, ↓reduceIte, real_inner_self_eq_norm_sq, a.orthonormal.1 m]
                simp
              · have hij : i ≠ j := fun h => hmn (hiff.mp h)
                simp only [hij, ↓reduceIte, a.orthonormal.2 hmn, Complex.ofReal_zero]
            | none =>
              have hjn := hidx_none j hj
              have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
              simp only [hij, ↓reduceIte]
              exact hι_ortho_rest (a m) j hjn.1 hjn.2.1 hjn.2.2
          | none =>
            cases hj : idx j with
            | some n =>
              have hin := hidx_none i hi
              have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
              simp only [hij, ↓reduceIte]
              rw [← inner_conj_symm, hι_ortho_rest (a n) i hin.1 hin.2.1 hin.2.2, map_zero]
            | none =>
              by_cases hij : i = j
              · subst hij; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 i]; simp
              · simp only [hij, ↓reduceIte, b₀.orthonormal.2 hij]
        obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
        have hsum1 := f.basis_sum b₀
        have hsum2 := f.basis_sum b'
        let S : Finset d := {k₀, k₁, k₂}
        have hsplit : ∀ g : d → ℝ, ∑ i : d, g i =
            (g k₀ + g k₁ + g k₂) + ∑ i ∈ Finset.univ \ S, g i := fun g => by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
          congr 1
          simp only [S, Finset.sum_insert (show k₀ ∉ ({k₁, k₂} : Finset d) by simp [hk01, hk2_ne0.symm]),
            Finset.sum_insert (show k₁ ∉ ({k₂} : Finset d) by simp [hk2_ne1.symm]),
            Finset.sum_singleton]
          ring
        have hrest : ∑ i ∈ Finset.univ \ S, f.toFun (b' i) =
            ∑ i ∈ Finset.univ \ S, f.toFun (b₀ i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
          have hi0 : i ≠ k₀ := fun h => hnot (by simp [S, h])
          have hi1 : i ≠ k₁ := fun h => hnot (by simp [S, h])
          have hi2 : i ≠ k₂ := fun h => hnot (by simp [S, h])
          rw [hb' i trivial]
          simp only [w, idx, hi0, hi1, hi2, ↓reduceIte]
        have hb'0 : b' k₀ = ι (a 0) := by rw [hb' k₀ trivial]; simp only [w, idx, ↓reduceIte]
        have hb'1 : b' k₁ = ι (a 1) := by rw [hb' k₁ trivial]; simp only [w, idx, hk01.symm, ↓reduceIte]
        have hb'2 : b' k₂ = ι (a 2) := by
          rw [hb' k₂ trivial]; simp only [w, idx, hk2_ne0, hk2_ne1, ↓reduceIte]
        rw [hsplit (fun i => f.toFun (b₀ i)), hbk0, hbk1] at hsum1
        rw [hsplit (fun i => f.toFun (b' i)), hb'0, hb'1, hb'2, hrest] at hsum2
        rw [Fin.sum_univ_three]
        change f.toFun (ι (a 0)) + f.toFun (ι (a 1)) + f.toFun (ι (a 2)) =
          f.toFun u₀ + f.toFun u₁ + f.toFun (b₀ k₂)
        linarith }
  obtain ⟨T, hTsym, _, _, hT⟩ := gleason_real3 fR
  have hT01 : T 1 0 = T 0 1 := congrFun₂ hTsym 0 1
  have hι_e0 : ι e0R3 = u₀ := by simp [ι, e0R3, mkR3_zero, mkR3_one, mkR3_two]
  have hι_e1 : ι e1R3 = u₁ := by simp [ι, e1R3, mkR3_zero, mkR3_one, mkR3_two]
  have hT00 : T 0 0 = f.toFun u₀ := by
    have h := hT e0R3 norm_e0R3
    change f.toFun (ι e0R3) = _ at h
    rw [hι_e0] at h
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e0R3,
      mkR3_zero, mkR3_one, mkR3_two] at h
    linarith
  have hT11 : T 1 1 = f.toFun u₁ := by
    have h := hT e1R3 norm_e1R3
    change f.toFun (ι e1R3) = _ at h
    rw [hι_e1] at h
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e1R3,
      mkR3_zero, mkR3_one, mkR3_two] at h
    linarith
  let s2 := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let x45 : Vec3 := mkR3 (1 / s2) (1 / s2) 0
  have hx45 : ‖x45‖ = 1 := by
    rw [norm_eq_one_iff_R3]; simp only [x45, mkR3_zero, mkR3_one, mkR3_two]
    field_simp [hs2_pos.ne']; linarith
  have hι_x45 : ι x45 = ((1 / s2 : ℝ) : ℂ) • (u₀ + u₁) := by
    simp only [ι, x45, mkR3_zero, mkR3_one, mkR3_two, Complex.ofReal_zero, zero_smul, add_zero,
      smul_add]
  have hT01_val : T 0 1 = f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) - (f.toFun u₀ + f.toFun u₁) / 2 := by
    have h := hT x45 hx45
    change f.toFun (ι x45) = _ at h
    rw [hι_x45] at h
    change f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) = _ at h
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, x45,
      mkR3_zero, mkR3_one, mkR3_two] at h
    have hinv2 : (1 / s2) * (1 / s2) = 1 / 2 := by
      rw [one_div_mul_one_div, ← sq, hs2_sq]
    have hsimp : 1 / s2 * (T 0 0 * (1 / s2) + T 0 1 * (1 / s2) + T 0 2 * 0) +
        1 / s2 * (T 1 0 * (1 / s2) + T 1 1 * (1 / s2) + T 1 2 * 0) +
        0 * (T 2 0 * (1 / s2) + T 2 1 * (1 / s2) + T 2 2 * 0) =
        (T 0 0 + T 1 1) / 2 + T 0 1 := by
      rw [hT01]
      linear_combination (T 0 0 + T 1 1 + 2 * T 0 1) * hinv2
    rw [hsimp, hT00, hT11] at h
    linarith
  intro θ
  let xθ : Vec3 := mkR3 (Real.cos θ) (Real.sin θ) 0
  have hxθ : ‖xθ‖ = 1 := by
    rw [norm_eq_one_iff_R3]; simp only [xθ, mkR3_zero, mkR3_one, mkR3_two]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have h := hT xθ hxθ
  have hι_xθ : ι xθ = (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁ := by
    simp only [ι, xθ, mkR3_zero, mkR3_one, mkR3_two, Complex.ofReal_zero, zero_smul, add_zero]
  change f.toFun (ι xθ) = _ at h
  rw [hι_xθ] at h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, xθ,
    mkR3_zero, mkR3_one, mkR3_two] at h
  rw [h, hT01, hT00, hT11, hT01_val]
  ring

private def blochVec (z₀ z₁ : ℂ) : Vec3 :=
  mkR3 (2 * (star z₀ * z₁).re) (2 * (star z₀ * z₁).im) (‖z₀‖ ^ 2 - ‖z₁‖ ^ 2)

private theorem blochVec_inner_eq (z₀ z₁ w₀ w₁ : ℂ)
    (hz : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1) (hw : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 1) :
    inner ℝ (blochVec z₀ z₁) (blochVec w₀ w₁) = 2 * ‖star z₀ * w₀ + star z₁ * w₁‖ ^ 2 - 1 := by
  have hzn0 : ‖z₀‖ ^ 2 = z₀.re ^ 2 + z₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hzn1 : ‖z₁‖ ^ 2 = z₁.re ^ 2 + z₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwn0 : ‖w₀‖ ^ 2 = w₀.re ^ 2 + w₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwn1 : ‖w₁‖ ^ 2 = w₁.re ^ 2 + w₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hprod : ‖star z₀ * w₀ + star z₁ * w₁‖ ^ 2 =
      (star z₀ * w₀ + star z₁ * w₁).re ^ 2 + (star z₀ * w₀ + star z₁ * w₁).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [inner_R3_eq, hprod]
  simp only [blochVec, mkR3_zero, mkR3_one, mkR3_two, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    hzn0, hzn1, hwn0, hwn1] at hz hw ⊢
  nlinarith

private def blochLift (a : Vec3) : ℂ × ℂ :=
  if a 2 = -1 then (0, 1)
  else (((Real.sqrt ((1 + a 2) / 2) : ℝ) : ℂ),
    (⟨a 0, a 1⟩ : ℂ) / ((Real.sqrt (2 * (1 + a 2)) : ℝ) : ℂ))

private theorem blochLift_norm (a : Vec3) (ha : ‖a‖ = 1) :
    ‖(blochLift a).fst‖ ^ 2 + ‖(blochLift a).snd‖ ^ 2 = 1 := by
  have hasq := (norm_eq_one_iff_R3 a).mp ha
  by_cases hneg : a 2 = -1
  · simp [blochLift, hneg]
  · have hpos : 0 < 1 + a 2 := by
      have hge : -1 ≤ a 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact hneg (by linarith))
    simp only [blochLift, hneg, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (1 + a 2) / 2),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + a 2))]
    have hnum : ‖(⟨a 0, a 1⟩ : ℂ)‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnum]
    field_simp [hpos.ne']
    nlinarith

private theorem blochLift_vec (a : Vec3) (ha : ‖a‖ = 1) :
    blochVec (blochLift a).fst (blochLift a).snd = a := by
  have hasq := (norm_eq_one_iff_R3 a).mp ha
  by_cases hneg : a 2 = -1
  · have ha01 : a 0 = 0 ∧ a 1 = 0 := by
      rw [hneg] at hasq
      exact ⟨by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)],
        by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]⟩
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [blochVec, blochLift, hneg, ha01.1, ha01.2, mkR3]
  · have hpos : 0 < 1 + a 2 := by
      have hge : -1 ≤ a 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact hneg (by linarith))
    have hsqrt_mul : Real.sqrt ((1 + a 2) / 2) / Real.sqrt (2 * (1 + a 2)) = 1 / 2 := by
      have h1 : Real.sqrt (2 * (1 + a 2)) = 2 * Real.sqrt ((1 + a 2) / 2) := by
        have : 2 * (1 + a 2) = 4 * ((1 + a 2) / 2) := by ring
        rw [this, Real.sqrt_mul (by norm_num)]
        have h4 : Real.sqrt 4 = 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [h1]
      have hsne : Real.sqrt ((1 + a 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsne]
    have hprod : star (blochLift a).fst * (blochLift a).snd =
        ((1 / 2 : ℝ) : ℂ) * (⟨a 0, a 1⟩ : ℂ) := by
      simp only [blochLift, hneg, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      calc ((Real.sqrt ((1 + a 2) / 2) : ℝ) : ℂ) *
            ((⟨a 0, a 1⟩ : ℂ) / ((Real.sqrt (2 * (1 + a 2)) : ℝ) : ℂ))
        _ = (((Real.sqrt ((1 + a 2) / 2) / Real.sqrt (2 * (1 + a 2)) : ℝ) : ℂ)) *
            (⟨a 0, a 1⟩ : ℂ) := by rw [Complex.ofReal_div]; ring
        _ = ((1 / 2 : ℝ) : ℂ) * (⟨a 0, a 1⟩ : ℂ) := by rw [hsqrt_mul]
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i
    · change 2 * (star (blochLift a).fst * (blochLift a).snd).re = a 0
      rw [hprod]; simp
    · change 2 * (star (blochLift a).fst * (blochLift a).snd).im = a 1
      rw [hprod]; simp
    · change ‖(blochLift a).fst‖ ^ 2 - ‖(blochLift a).snd‖ ^ 2 = a 2
      have h1 := blochLift_norm a ha
      have h2 : ‖(blochLift a).fst‖ ^ 2 = (1 + a 2) / 2 := by
        simp only [blochLift, hneg, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity : 0 ≤ (1 + a 2) / 2)]
      linarith

omit [DecidableEq d] in
private theorem span2_inner_comb {u₀ u₁ : EuclideanSpace ℂ d}
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (a₀ a₁ b₀ b₁ : ℂ) :
    inner ℂ (a₀ • u₀ + a₁ • u₁) (b₀ • u₀ + b₁ • u₁) = star a₀ * b₀ + star a₁ * b₁ := by
  have h10 : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu0]; simp
  have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; simp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h00, h11, h01, h10, Complex.star_def]
  ring

omit [DecidableEq d] in
private theorem span2_norm_comb {u₀ u₁ : EuclideanSpace ℂ d}
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (a₀ a₁ : ℂ) :
    ‖a₀ • u₀ + a₁ • u₁‖ ^ 2 = ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 := by
  have h1 : ((‖a₀ • u₀ + a₁ • u₁‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (a₀ • u₀ + a₁ • u₁) (a₀ • u₀ + a₁ • u₁) := norm_sq_ofReal_eq_inner_C _
  rw [span2_inner_comb hu0 hu1 h01] at h1
  have h2 : star a₀ * a₀ + star a₁ * a₁ = ((‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]
  rw [h2] at h1
  exact Complex.ofReal_injective h1

private theorem complexFrame_pair_sum (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (a₀ a₁ b₀ b₁ : ℂ)
    (ha : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 = 1) (hb : ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 = 1)
    (hab : star a₀ * b₀ + star a₁ * b₁ = 0) :
    f.toFun (a₀ • u₀ + a₁ • u₁) + f.toFun (b₀ • u₀ + b₁ • u₁) = f.toFun u₀ + f.toFun u₁ := by
  have h10 : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu0]; simp
  have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; simp
  have hna : ‖a₀ • u₀ + a₁ • u₁‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 a₀ a₁; rw [ha] at this
    nlinarith [norm_nonneg (a₀ • u₀ + a₁ • u₁)]
  have hnb : ‖b₀ • u₀ + b₁ • u₁‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 b₀ b₁; rw [hb] at this
    nlinarith [norm_nonneg (b₀ • u₀ + b₁ • u₁)]
  by_cases ha0 : a₀ = 0
  · have ha1 : ‖a₁‖ = 1 := by
      rw [ha0, norm_zero, zero_pow (by norm_num), zero_add] at ha; nlinarith [norm_nonneg a₁]
    have hb1 : b₁ = 0 := by
      rw [ha0, star_zero, zero_mul, zero_add] at hab
      exact (mul_eq_zero.mp hab).resolve_left (star_ne_zero.mpr (norm_pos_iff.mp (by linarith)))
    have hb0 : ‖b₀‖ = 1 := by
      rw [hb1, norm_zero, zero_pow (by norm_num), add_zero] at hb; nlinarith [norm_nonneg b₀]
    rw [ha0, zero_smul, zero_add, hb1, zero_smul, add_zero,
      complexFrame_phase_invariant (by omega) f hu1 ha1,
      complexFrame_phase_invariant (by omega) f hu0 hb0]
    ring
  · by_cases ha1 : a₁ = 0
    · have ha0' : ‖a₀‖ = 1 := by
        rw [ha1, norm_zero, zero_pow (by norm_num), add_zero] at ha; nlinarith [norm_nonneg a₀]
      have hb0 : b₀ = 0 := by
        rw [ha1, star_zero, zero_mul, add_zero] at hab
        exact (mul_eq_zero.mp hab).resolve_left (star_ne_zero.mpr ha0)
      have hb1 : ‖b₁‖ = 1 := by
        rw [hb0, norm_zero, zero_pow (by norm_num), zero_add] at hb; nlinarith [norm_nonneg b₁]
      rw [ha1, zero_smul, add_zero, hb0, zero_smul, zero_add,
        complexFrame_phase_invariant (by omega) f hu0 ha0',
        complexFrame_phase_invariant (by omega) f hu1 hb1]
    · let ζ₀ : ℂ := a₀ / (‖a₀‖ : ℂ)
      let ζ₁ : ℂ := a₁ / (‖a₁‖ : ℂ)
      have hζ0 : ‖ζ₀‖ = 1 := by
        simp only [ζ₀, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a₀)]
        exact div_self (norm_ne_zero_iff.mpr ha0)
      have hζ1 : ‖ζ₁‖ = 1 := by
        simp only [ζ₁, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a₁)]
        exact div_self (norm_ne_zero_iff.mpr ha1)
      let ζ : ℂ := ζ₁ / ζ₀
      have hζ : ‖ζ‖ = 1 := by simp only [ζ, norm_div, hζ1, hζ0, div_one]
      let u₁' : EuclideanSpace ℂ d := ζ • u₁
      have hu1' : ‖u₁'‖ = 1 := by rw [norm_smul, hζ, hu1, one_mul]
      have h01' : inner ℂ u₀ u₁' = 0 := by rw [inner_smul_right, h01, mul_zero]
      let θ : ℝ := Complex.arg ⟨‖a₀‖, ‖a₁‖⟩
      have hzn_ab : ‖(⟨‖a₀‖, ‖a₁‖⟩ : ℂ)‖ = 1 := by
        have hsq : ‖(⟨‖a₀‖, ‖a₁‖⟩ : ℂ)‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using ha
        nlinarith [norm_nonneg (⟨‖a₀‖, ‖a₁‖⟩ : ℂ)]
      have hcos : Real.cos θ = ‖a₀‖ := by
        have h := Complex.cos_arg (show (⟨‖a₀‖, ‖a₁‖⟩ : ℂ) ≠ 0 by
          intro h0; exact ha0 (norm_eq_zero.mp (congrArg Complex.re h0)))
        rw [hzn_ab, div_one] at h; exact h
      have hsin : Real.sin θ = ‖a₁‖ := by
        have h := Complex.sin_arg (⟨‖a₀‖, ‖a₁‖⟩ : ℂ)
        rw [hzn_ab, div_one] at h; exact h
      let va : EuclideanSpace ℂ d := (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁'
      let vb : EuclideanSpace ℂ d := (-Real.sin θ : ℂ) • u₀ + (Real.cos θ : ℂ) • u₁'
      have hva_eq : a₀ • u₀ + a₁ • u₁ = ζ₀ • va := by
        simp only [va, u₁', smul_add, smul_smul, hcos, hsin, ζ, ζ₀, ζ₁]
        have h1 : a₀ / (‖a₀‖ : ℂ) * (‖a₀‖ : ℂ) = a₀ :=
          div_mul_cancel₀ a₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))
        have h2 : a₀ / (‖a₀‖ : ℂ) * ((‖a₁‖ : ℂ) * (a₁ / (‖a₁‖ : ℂ) / (a₀ / (‖a₀‖ : ℂ)))) = a₁ := by
          have hne0 : a₀ / (‖a₀‖ : ℂ) ≠ 0 :=
            div_ne_zero ha0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))
          have hne1 : (‖a₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha1)
          field_simp [hne0, hne1]
        rw [h1, h2]
      have hvb_norm : ‖vb‖ = 1 := by
        have hsq : ‖vb‖ ^ 2 = 1 := by
          rw [span2_norm_comb hu0 hu1' h01']
          simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          linarith [Real.cos_sq_add_sin_sq θ]
        nlinarith [norm_nonneg vb]
      have hvb_eq : ∃ η : ℂ, ‖η‖ = 1 ∧ b₀ • u₀ + b₁ • u₁ = η • vb := by
        have hva_orth : inner ℂ va (b₀ • u₀ + b₁ • u₁) = 0 := by
          have h1 : inner ℂ (ζ₀ • va) (b₀ • u₀ + b₁ • u₁) = 0 := by
            rw [← hva_eq, span2_inner_comb hu0 hu1 h01, hab]
          rw [inner_smul_left] at h1
          exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_pos_iff.mp (by linarith)))
        have horth_eq : (Real.cos θ : ℂ) * b₀ + (Real.sin θ : ℂ) * (star ζ * b₁) = 0 := by
          have h1 := hva_orth
          simp only [va, u₁', inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, h00, h11, h01, h10, Complex.conj_ofReal] at h1
          rw [Complex.star_def]
          linear_combination h1
        let η : ℂ := (-Real.sin θ : ℂ) * b₀ + (Real.cos θ : ℂ) * (star ζ * b₁)
        have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq θ
        have hζmul : ζ * star ζ = 1 := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', hζ]; simp
        have hc0 : b₀ = η * (-Real.sin θ : ℂ) := by
          simp only [η]
          linear_combination -b₀ * hcs + (Real.cos θ : ℂ) * horth_eq
        have hc1 : star ζ * b₁ = η * (Real.cos θ : ℂ) := by
          simp only [η]
          linear_combination -(star ζ * b₁) * hcs + (Real.sin θ : ℂ) * horth_eq
        have hdecomp : b₀ • u₀ + b₁ • u₁ = η • vb := by
          have hu1_eq : b₁ • u₁ = (star ζ * b₁) • u₁' := by
            simp only [u₁', smul_smul]; congr 1
            calc b₁ = 1 * b₁ := (one_mul b₁).symm
              _ = (ζ * star ζ) * b₁ := by rw [hζmul]
              _ = star ζ * b₁ * ζ := by ring
          rw [hu1_eq, hc0, hc1]
          simp only [vb, smul_add, smul_smul]
        have hη_norm : ‖η‖ = 1 := by
          have := hnb; rw [hdecomp, norm_smul, hvb_norm, mul_one] at this; exact this
        exact ⟨η, hη_norm, hdecomp⟩
      obtain ⟨η, hη, hvb_eq⟩ := hvb_eq
      have hfa : f.toFun (a₀ • u₀ + a₁ • u₁) = f.toFun va := by
        rw [hva_eq, complexFrame_phase_invariant (by omega) f (by
          have := hna; rw [hva_eq, norm_smul, hζ0, one_mul] at this; exact this) hζ0]
      have hfb : f.toFun (b₀ • u₀ + b₁ • u₁) = f.toFun vb := by
        rw [hvb_eq, complexFrame_phase_invariant (by omega) f hvb_norm hη]
      have hcs1 := complexFrame_real2_cos_sin hd f hu0 hu1' h01' θ
      have hcs2 := complexFrame_real2_cos_sin hd f hu0 hu1' h01' (θ + Real.pi / 2)
      have hvb_trig : (Real.cos (θ + Real.pi / 2) : ℂ) • u₀ +
          (Real.sin (θ + Real.pi / 2) : ℂ) • u₁' = vb := by
        rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; rfl
      rw [hvb_trig, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hcs2
      have hfu1' : f.toFun u₁' = f.toFun u₁ :=
        complexFrame_phase_invariant (by omega) f hu1 hζ
      rw [hfa, hfb, hcs1, hcs2, hfu1']
      have htrig := Real.cos_sq_add_sin_sq θ
      linear_combination (f.toFun u₀ + f.toFun u₁) * htrig

private theorem complexFrame_same_bloch (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (a₀ a₁ b₀ b₁ : ℂ)
    (ha : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 = 1) (hb : ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 = 1)
    (hbv : blochVec a₀ a₁ = blochVec b₀ b₁) :
    f.toFun (a₀ • u₀ + a₁ • u₁) = f.toFun (b₀ • u₀ + b₁ • u₁) := by
  have hna : ‖a₀ • u₀ + a₁ • u₁‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 a₀ a₁; rw [ha] at this
    nlinarith [norm_nonneg (a₀ • u₀ + a₁ • u₁)]
  have hnb : ‖b₀ • u₀ + b₁ • u₁‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 b₀ b₁; rw [hb] at this
    nlinarith [norm_nonneg (b₀ • u₀ + b₁ • u₁)]
  have hbnorm : ‖blochVec a₀ a₁‖ = 1 := by
    have h1 := blochVec_inner_eq a₀ a₁ a₀ a₁ ha ha
    have hself : star a₀ * a₀ + star a₁ * a₁ = 1 := by
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add,
        ha, Complex.ofReal_one]
    rw [hself, norm_one, one_pow, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (blochVec a₀ a₁)]
  have hin := blochVec_inner_eq a₀ a₁ b₀ b₁ ha hb
  rw [← hbv, real_inner_self_eq_norm_sq, hbnorm, one_pow] at hin
  let ζ : ℂ := star a₀ * b₀ + star a₁ * b₁
  have hζ : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg ζ]
  have hdiff : (b₀ • u₀ + b₁ • u₁) = ζ • (a₀ • u₀ + a₁ • u₁) := by
    have h0 : ‖(b₀ • u₀ + b₁ • u₁) - ζ • (a₀ • u₀ + a₁ • u₁)‖ ^ 2 = 0 := by
      have h1 : ((‖(b₀ • u₀ + b₁ • u₁) - ζ • (a₀ • u₀ + a₁ • u₁)‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ ((b₀ • u₀ + b₁ • u₁) - ζ • (a₀ • u₀ + a₁ • u₁))
            ((b₀ • u₀ + b₁ • u₁) - ζ • (a₀ • u₀ + a₁ • u₁)) :=
        norm_sq_ofReal_eq_inner_C _
      have hba : inner ℂ (a₀ • u₀ + a₁ • u₁) (b₀ • u₀ + b₁ • u₁) = ζ :=
        span2_inner_comb hu0 hu1 h01 a₀ a₁ b₀ b₁
      have hab : inner ℂ (b₀ • u₀ + b₁ • u₁) (a₀ • u₀ + a₁ • u₁) = star ζ := by
        rw [← inner_conj_symm, hba]; rfl
      have haa : inner ℂ (a₀ • u₀ + a₁ • u₁) (a₀ • u₀ + a₁ • u₁) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hna]; simp
      have hbb : inner ℂ (b₀ • u₀ + b₁ • u₁) (b₀ • u₀ + b₁ • u₁) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnb]; simp
      have hζ2 : star ζ * ζ = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hζ]; simp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        haa, hbb, hba, hab] at h1
      have hzero : (1 : ℂ) - (starRingEnd ℂ) ζ * ζ -
          ζ * (star ζ - (starRingEnd ℂ) ζ * 1) = 0 := by
        rw [Complex.star_def] at hζ2 ⊢
        linear_combination -hζ2
      rw [hzero] at h1
      exact Complex.ofReal_injective h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  rw [hdiff, complexFrame_phase_invariant (by omega) f hna hζ]

private def blochF (f : ComplexFrameFunction d) (u₀ u₁ : EuclideanSpace ℂ d) (a : Vec3) : ℝ :=
  f.toFun ((blochLift a).fst • u₀ + (blochLift a).snd • u₁)

private def blochH (f : ComplexFrameFunction d) (u₀ u₁ : EuclideanSpace ℂ d) (x : Vec3) : ℝ :=
  if x = 0 then 0
  else ‖x‖ * (blochF f u₀ u₁ (‖x‖⁻¹ • x) - (f.toFun u₀ + f.toFun u₁) / 2)

private theorem blochF_neg (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (a : Vec3) (ha : ‖a‖ = 1) :
    blochF f u₀ u₁ (-a) + blochF f u₀ u₁ a = f.toFun u₀ + f.toFun u₁ := by
  have hna : ‖-a‖ = 1 := by simpa using ha
  have h1 := blochLift_norm (-a) hna
  have h2 := blochLift_norm a ha
  have hin := blochVec_inner_eq (blochLift (-a)).fst (blochLift (-a)).snd
    (blochLift a).fst (blochLift a).snd h1 h2
  rw [blochLift_vec (-a) hna, blochLift_vec a ha, inner_neg_left,
    real_inner_self_eq_norm_sq, ha] at hin
  have hzero : star (blochLift (-a)).fst * (blochLift a).fst +
      star (blochLift (-a)).snd * (blochLift a).snd = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact complexFrame_pair_sum hd f hu0 hu1 h01 _ _ _ _ h1 h2 hzero

private theorem blochH_ortho_add (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0)
    (x y : Vec3) (hxy : inner ℝ x y = 0) :
    blochH f u₀ u₁ (x + y) = blochH f u₀ u₁ x + blochH f u₀ u₁ y := by
  let W₂ : ℝ := f.toFun u₀ + f.toFun u₁
  by_cases hx : x = 0
  · simp [blochH, hx]
  by_cases hy : y = 0
  · simp [blochH, hy]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a : Vec3 := ‖x‖⁻¹ • x
  let b : Vec3 := ‖y‖⁻¹ • y
  have ha : ‖a‖ = 1 := by
    simp only [a, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_cancel₀ hxpos.ne']
  have hb : ‖b‖ = 1 := by
    simp only [b, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos),
      inv_mul_cancel₀ hypos.ne']
  have hab : inner ℝ a b = 0 := by
    simp only [a, b, inner_smul_left, inner_smul_right, hxy, mul_zero]
  let R : ℝ := ‖x + y‖
  have hR2 : R ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [R, norm_add_sq_real, hxy]; ring
  have hRpos : 0 < R := by
    have : 0 < R ^ 2 := by rw [hR2]; positivity
    nlinarith [norm_nonneg (x + y)]
  have hxy_ne : x + y ≠ 0 := norm_pos_iff.mp hRpos
  let c : Vec3 := R⁻¹ • (x + y)
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    change R⁻¹ * R = 1
    exact inv_mul_cancel₀ hRpos.ne'
  let t : ℝ := Complex.arg ⟨‖x‖ / R, ‖y‖ / R⟩
  have hzn : ‖(⟨‖x‖ / R, ‖y‖ / R⟩ : ℂ)‖ = 1 := by
    have hsq : ‖(⟨‖x‖ / R, ‖y‖ / R⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp [hRpos.ne']; linarith [hR2]
    nlinarith [norm_nonneg (⟨‖x‖ / R, ‖y‖ / R⟩ : ℂ)]
  have hzne : (⟨‖x‖ / R, ‖y‖ / R⟩ : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcost : Real.cos t = ‖x‖ / R := by
    have h := Complex.cos_arg hzne; rw [hzn, div_one] at h; exact h
  have hsint : Real.sin t = ‖y‖ / R := by
    have h := Complex.sin_arg (⟨‖x‖ / R, ‖y‖ / R⟩ : ℂ); rw [hzn, div_one] at h; exact h
  have hc_eq : c = Real.cos t • a + Real.sin t • b := by
    simp only [c, a, b, hcost, hsint, smul_add, smul_smul]
    have h1 : ‖x‖ / R * ‖x‖⁻¹ = R⁻¹ := by field_simp [hxpos.ne', hRpos.ne']
    have h2 : ‖y‖ / R * ‖y‖⁻¹ = R⁻¹ := by field_simp [hypos.ne', hRpos.ne']
    rw [h1, h2]
  let p0 := blochLift a
  let p1 := blochLift (-a)
  let pb := blochLift b
  have hp0 : ‖p0.fst‖ ^ 2 + ‖p0.snd‖ ^ 2 = 1 := blochLift_norm a ha
  have hp1 : ‖p1.fst‖ ^ 2 + ‖p1.snd‖ ^ 2 = 1 := blochLift_norm (-a) (by simpa using ha)
  have hpb : ‖pb.fst‖ ^ 2 + ‖pb.snd‖ ^ 2 = 1 := blochLift_norm b hb
  let v₀ : EuclideanSpace ℂ d := p0.fst • u₀ + p0.snd • u₁
  let v₁ : EuclideanSpace ℂ d := p1.fst • u₀ + p1.snd • u₁
  let vb : EuclideanSpace ℂ d := pb.fst • u₀ + pb.snd • u₁
  have hv0 : ‖v₀‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 p0.fst p0.snd; rw [hp0] at this; nlinarith [norm_nonneg v₀]
  have hv1 : ‖v₁‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 p1.fst p1.snd; rw [hp1] at this; nlinarith [norm_nonneg v₁]
  have hvb_norm : ‖vb‖ = 1 := by
    have := span2_norm_comb hu0 hu1 h01 pb.fst pb.snd; rw [hpb] at this; nlinarith [norm_nonneg vb]
  have hv01 : inner ℂ v₀ v₁ = 0 := by
    rw [span2_inner_comb hu0 hu1 h01]
    have hin := blochVec_inner_eq p0.fst p0.snd p1.fst p1.snd hp0 hp1
    rw [blochLift_vec a ha, blochLift_vec (-a) (by simpa using ha), inner_neg_right,
      real_inner_self_eq_norm_sq, ha] at hin
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  let α : ℂ := inner ℂ v₀ vb
  let β : ℂ := inner ℂ v₁ vb
  have hα2 : ‖α‖ ^ 2 = 1 / 2 := by
    have hin := blochVec_inner_eq p0.fst p0.snd pb.fst pb.snd hp0 hpb
    rw [blochLift_vec a ha, blochLift_vec b hb, hab] at hin
    change ‖inner ℂ v₀ vb‖ ^ 2 = 1 / 2
    rw [span2_inner_comb hu0 hu1 h01]; linarith
  have hβ2 : ‖β‖ ^ 2 = 1 / 2 := by
    have hin := blochVec_inner_eq p1.fst p1.snd pb.fst pb.snd hp1 hpb
    rw [blochLift_vec (-a) (by simpa using ha), blochLift_vec b hb, inner_neg_left, hab, neg_zero] at hin
    change ‖inner ℂ v₁ vb‖ ^ 2 = 1 / 2
    rw [span2_inner_comb hu0 hu1 h01]; linarith
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg α])
  have hβ_ne : β ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg β])
  let ζ : ℂ := (β / (‖β‖ : ℂ)) / (α / (‖α‖ : ℂ))
  have hζ : ‖ζ‖ = 1 := by
    simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hα_ne), div_self (norm_ne_zero_iff.mpr hβ_ne), div_one]
  let v₁' : EuclideanSpace ℂ d := ζ • v₁
  have hv1' : ‖v₁'‖ = 1 := by rw [norm_smul, hζ, hv1, one_mul]
  have hv01' : inner ℂ v₀ v₁' = 0 := by rw [inner_smul_right, hv01, mul_zero]
  have hvb_eq : vb = (α / (‖α‖ : ℂ)) • (((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₀ + v₁')) := by
    have hs2_nn : 0 ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
    have hs2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hαnorm : ‖α‖ = 1 / Real.sqrt 2 := by nlinarith [norm_nonneg α, hs2_nn]
    have hβnorm : ‖β‖ = 1 / Real.sqrt 2 := by nlinarith [norm_nonneg β, hs2_nn]
    have hvb_dec : vb = α • v₀ + β • v₁ := by
      have h0 : ‖vb - (α • v₀ + β • v₁)‖ ^ 2 = 0 := by
        have h1 : ((‖vb - (α • v₀ + β • v₁)‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (vb - (α • v₀ + β • v₁)) (vb - (α • v₀ + β • v₁)) :=
          norm_sq_ofReal_eq_inner_C _
        have hvv : inner ℂ vb vb = 1 := by rw [inner_self_eq_norm_sq_to_K, hvb_norm]; simp
        have hv00 : inner ℂ v₀ v₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv0]; simp
        have hv11 : inner ℂ v₁ v₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; simp
        have hv10 : inner ℂ v₁ v₀ = 0 := by rw [← inner_conj_symm, hv01, map_zero]
        have hba0 : inner ℂ vb v₀ = star α := by rw [← inner_conj_symm]; rfl
        have hba1 : inner ℂ vb v₁ = star β := by rw [← inner_conj_symm]; rfl
        have hv0b : inner ℂ v₀ vb = α := rfl
        have hv1b : inner ℂ v₁ vb = β := rfl
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, hvv, hv00, hv11, hv01, hv10, hba0, hba1,
          hv0b, hv1b] at h1
        have hαc : (starRingEnd ℂ) α * α = ((1 / 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, hα2]
        have hβc : (starRingEnd ℂ) β * β = ((1 / 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, hβ2]
        have hzero : (1 : ℂ) - ((starRingEnd ℂ) α * α + (starRingEnd ℂ) β * β) -
            (α * (star α - ((starRingEnd ℂ) α * 1 + (starRingEnd ℂ) β * 0)) +
              β * (star β - ((starRingEnd ℂ) α * 0 + (starRingEnd ℂ) β * 1))) = 0 := by
          rw [Complex.star_def]
          have h12 : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; norm_num
          linear_combination -hαc - hβc - h12
        rw [hzero] at h1
        exact Complex.ofReal_injective h1
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    rw [hvb_dec]
    simp only [v₁', smul_add, smul_smul, ζ, ← hαnorm]
    have h1 : α / (‖α‖ : ℂ) * (‖α‖ : ℂ) = α :=
      div_mul_cancel₀ α (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα_ne))
    have h2 : α / (‖α‖ : ℂ) * ((‖α‖ : ℂ) * (β / (‖β‖ : ℂ) / (α / (‖α‖ : ℂ)))) = β := by
      have hne1 : α / (‖α‖ : ℂ) ≠ 0 :=
        div_ne_zero hα_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα_ne))
      have hne2 : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ_ne)
      have heq : (‖α‖ : ℂ) = (‖β‖ : ℂ) := by rw [hαnorm, hβnorm]
      rw [heq]; field_simp [hne1, hne2]
    rw [h1, h2]
  let ψ : EuclideanSpace ℂ d := (Real.cos (t / 2) : ℂ) • v₀ + (Real.sin (t / 2) : ℂ) • v₁'
  let w₀ : ℂ := (Real.cos (t / 2) : ℂ) * p0.fst + (Real.sin (t / 2) : ℂ) * (ζ * p1.fst)
  let w₁ : ℂ := (Real.cos (t / 2) : ℂ) * p0.snd + (Real.sin (t / 2) : ℂ) * (ζ * p1.snd)
  have hψ_eq : ψ = w₀ • u₀ + w₁ • u₁ := by
    simp only [ψ, v₀, v₁', v₁, w₀, w₁]
    module
  have hw_norm : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 1 := by
    rw [← span2_norm_comb hu0 hu1 h01 w₀ w₁, ← hψ_eq]
    have h1 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := norm_sq_ofReal_eq_inner_C ψ
    have hv00 : inner ℂ v₀ v₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv0]; simp
    have hv11' : inner ℂ v₁' v₁' = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1']; simp
    have hv10' : inner ℂ v₁' v₀ = 0 := by rw [← inner_conj_symm, hv01', map_zero]
    simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hv00, hv11', hv01', hv10', Complex.conj_ofReal] at h1
    have hcs : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = (((Real.cos (t / 2)) ^ 2 + (Real.sin (t / 2)) ^ 2 : ℝ) : ℂ) := by
      rw [h1]; push_cast; ring
    rw [Complex.ofReal_injective hcs, Real.cos_sq_add_sin_sq]
  have hcos2 : Real.cos t = (Real.cos (t / 2)) ^ 2 - (Real.sin (t / 2)) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have hcs := Real.cos_sq_add_sin_sq (t / 2)
    have ht2 : 2 * (t / 2) = t := by ring
    rw [ht2] at h; linarith
  have hsin2 : Real.sin t = 2 * Real.cos (t / 2) * Real.sin (t / 2) := by
    have h := Real.sin_two_mul (t / 2)
    have ht2 : 2 * (t / 2) = t := by ring
    rw [ht2] at h; linarith
  have hcs1 := Real.cos_sq_add_sin_sq (t / 2)
  have hbloch_ψ : blochVec w₀ w₁ = c := by
    have hdot : ∀ q : Vec3, ‖q‖ = 1 → inner ℝ (blochVec w₀ w₁) q = inner ℝ c q := by
      intro q hq
      let pq := blochLift q
      have hpq := blochLift_norm q hq
      let φ : EuclideanSpace ℂ d := pq.fst • u₀ + pq.snd • u₁
      have h1 := blochVec_inner_eq w₀ w₁ pq.fst pq.snd hw_norm hpq
      rw [blochLift_vec q hq] at h1
      have h2 : star w₀ * pq.fst + star w₁ * pq.snd = inner ℂ ψ φ := by
        rw [hψ_eq, span2_inner_comb hu0 hu1 h01]
      rw [h2] at h1
      have hψφ : inner ℂ ψ φ =
          (Real.cos (t / 2) : ℂ) * inner ℂ v₀ φ + (Real.sin (t / 2) : ℂ) * inner ℂ v₁' φ := by
        simp only [ψ, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      have hsq_exp : ∀ (r s : ℝ) (z w : ℂ),
          ‖(r : ℂ) * z + (s : ℂ) * w‖ ^ 2 =
            r ^ 2 * ‖z‖ ^ 2 + s ^ 2 * ‖w‖ ^ 2 + 2 * r * s * (star z * w).re := by
        intro r s z w
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have hnorm0 : 2 * ‖inner ℂ v₀ φ‖ ^ 2 - 1 = inner ℝ a q := by
        have h := blochVec_inner_eq p0.fst p0.snd pq.fst pq.snd hp0 hpq
        rw [blochLift_vec a ha, blochLift_vec q hq] at h
        change 2 * ‖inner ℂ (p0.fst • u₀ + p0.snd • u₁) (pq.fst • u₀ + pq.snd • u₁)‖ ^ 2 - 1 = _
        rw [span2_inner_comb hu0 hu1 h01]
        exact h.symm
      have hnorm1 : 2 * ‖inner ℂ v₁' φ‖ ^ 2 - 1 = -inner ℝ a q := by
        have hsame : ‖inner ℂ v₁' φ‖ = ‖inner ℂ v₁ φ‖ := by
          simp only [v₁', inner_smul_left, norm_mul, RCLike.norm_conj, hζ, one_mul]
        rw [hsame]
        have h := blochVec_inner_eq p1.fst p1.snd pq.fst pq.snd hp1 hpq
        rw [blochLift_vec (-a) (by simpa using ha), blochLift_vec q hq, inner_neg_left] at h
        change 2 * ‖inner ℂ (p1.fst • u₀ + p1.snd • u₁) (pq.fst • u₀ + pq.snd • u₁)‖ ^ 2 - 1 = _
        rw [span2_inner_comb hu0 hu1 h01]
        exact h.symm
      have hcross : 2 * (star (inner ℂ v₀ φ) * inner ℂ v₁' φ).re = inner ℝ b q := by
        have hqb := blochVec_inner_eq pb.fst pb.snd pq.fst pq.snd hpb hpq
        rw [blochLift_vec b hb, blochLift_vec q hq] at hqb
        have hvbφ : ‖inner ℂ vb φ‖ ^ 2 = ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * inner ℂ v₀ φ +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * inner ℂ v₁' φ‖ ^ 2 := by
          rw [hvb_eq, inner_smul_left, norm_mul, RCLike.norm_conj]
          have hαu : ‖α / (‖α‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
              div_self (norm_ne_zero_iff.mpr hα_ne)]
          rw [hαu, one_mul, inner_smul_left, inner_add_left, Complex.conj_ofReal, mul_add]
        have hvb_in : star pb.fst * pq.fst + star pb.snd * pq.snd = inner ℂ vb φ :=
          (span2_inner_comb hu0 hu1 h01 _ _ _ _).symm
        rw [hvb_in, hvbφ, hsq_exp] at hqb
        have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hs2m : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
          rw [← sq]; exact hs2
        rw [hs2, mul_assoc (2 : ℝ) (1 / Real.sqrt 2), hs2m] at hqb
        linarith
      have hcq : inner ℝ c q =
          (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) * inner ℝ a q +
            (2 * Real.cos (t / 2) * Real.sin (t / 2)) * inner ℝ b q := by
        simp only [hc_eq, inner_add_left, real_inner_smul_left, hcos2, hsin2]
      rw [h1, hψφ, hsq_exp, hcq]
      linear_combination (Real.cos (t / 2)) ^ 2 * hnorm0 + (Real.sin (t / 2)) ^ 2 * hnorm1 +
        2 * Real.cos (t / 2) * Real.sin (t / 2) * hcross + hcs1
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i
    · change (blochVec w₀ w₁) 0 = c 0
      have h := hdot e0R3 norm_e0R3
      simp only [inner_R3_eq, e0R3, mkR3_zero, mkR3_one, mkR3_two] at h; linarith
    · change (blochVec w₀ w₁) 1 = c 1
      have h := hdot e1R3 norm_e1R3
      simp only [inner_R3_eq, e1R3, mkR3_zero, mkR3_one, mkR3_two] at h; linarith
    · change (blochVec w₀ w₁) 2 = c 2
      have h := hdot e2R3 norm_e2R3
      simp only [inner_R3_eq, e2R3, mkR3_zero, mkR3_one, mkR3_two] at h; linarith
  have hFc : blochF f u₀ u₁ c = f.toFun ψ := by
    rw [hψ_eq]
    exact complexFrame_same_bloch hd f hu0 hu1 h01 _ _ _ _ (blochLift_norm c hc) hw_norm
      (by rw [blochLift_vec c hc, hbloch_ψ])
  have hfb : blochF f u₀ u₁ b = f.toFun ((invSqrt2 : ℂ) • (v₀ + v₁')) := by
    change f.toFun vb = f.toFun (((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₀ + v₁'))
    rw [hvb_eq]
    have hαu : ‖α / (‖α‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
        div_self (norm_ne_zero_iff.mpr hα_ne)]
    have hmid_norm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₀ + v₁')‖ = 1 := by
      have h1 := hvb_norm
      rw [hvb_eq, norm_smul, hαu, one_mul] at h1; exact h1
    exact complexFrame_phase_invariant (by omega) f hmid_norm hαu
  have hf1' : f.toFun v₁' = blochF f u₀ u₁ (-a) :=
    complexFrame_phase_invariant (by omega) f hv1 hζ
  have htrig := complexFrame_real2_cos_sin hd f hv0 hv1' hv01' (t / 2)
  have hsum_a : blochF f u₀ u₁ (-a) + blochF f u₀ u₁ a = W₂ :=
    blochF_neg hd f hu0 hu1 h01 a ha
  have hF_eq : blochF f u₀ u₁ c - W₂ / 2 =
      Real.cos t * (blochF f u₀ u₁ a - W₂ / 2) + Real.sin t * (blochF f u₀ u₁ b - W₂ / 2) := by
    rw [hFc, htrig, ← hfb, hf1', hcos2, hsin2]
    change (Real.cos (t / 2)) ^ 2 * blochF f u₀ u₁ a +
        (Real.sin (t / 2)) ^ 2 * blochF f u₀ u₁ (-a) +
        2 * Real.cos (t / 2) * Real.sin (t / 2) *
          (blochF f u₀ u₁ b - (blochF f u₀ u₁ a + blochF f u₀ u₁ (-a)) / 2) - W₂ / 2 = _
    linear_combination ((Real.sin (t / 2)) ^ 2 - Real.cos (t / 2) * Real.sin (t / 2)) * hsum_a +
      (W₂ / 2) * hcs1
  have hHx : blochH f u₀ u₁ x = ‖x‖ * (blochF f u₀ u₁ a - W₂ / 2) := by
    simp only [blochH, hx, ↓reduceIte, a, W₂]
  have hHy : blochH f u₀ u₁ y = ‖y‖ * (blochF f u₀ u₁ b - W₂ / 2) := by
    simp only [blochH, hy, ↓reduceIte, b, W₂]
  have hHxy : blochH f u₀ u₁ (x + y) = R * (blochF f u₀ u₁ c - W₂ / 2) := by
    simp only [blochH, hxy_ne, ↓reduceIte, R, c, W₂]
  rw [hHxy, hHx, hHy, hF_eq, hcost, hsint]
  field_simp [hRpos.ne']

private theorem complexFrame_span2_hermitian (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    {u₀ u₁ : EuclideanSpace ℂ d} (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : inner ℂ u₀ u₁ = 0) :
    ∀ (z₀ z₁ : ℂ), ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1 →
      f.toFun (z₀ • u₀ + z₁ • u₁) =
        ‖z₀‖ ^ 2 * f.toFun u₀ + ‖z₁‖ ^ 2 * f.toFun u₁ +
          2 * (star z₀ * z₁).re *
            (f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) - (f.toFun u₀ + f.toFun u₁) / 2) +
          2 * (star z₀ * z₁).im *
            (f.toFun ((invSqrt2 : ℂ) • (u₀ + Complex.I • u₁)) - (f.toFun u₀ + f.toFun u₁) / 2) := by
  let W₂ : ℝ := f.toFun u₀ + f.toFun u₁
  have hH_unit : ∀ a : Vec3, ‖a‖ = 1 → blochH f u₀ u₁ a = blochF f u₀ u₁ a - W₂ / 2 := by
    intro a ha
    have hne : a ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [blochH, hne, ↓reduceIte, ha, inv_one, one_smul, one_mul, W₂]
  have hH_smul : ∀ r : ℝ, ∀ x : Vec3, blochH f u₀ u₁ (r • x) = r * blochH f u₀ u₁ x := by
    intro r x
    by_cases hr : r = 0
    · simp [blochH, hr]
    by_cases hx : x = 0
    · simp [blochH, hx]
    have hrx : r • x ≠ 0 := smul_ne_zero hr hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [blochH, hrx, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · rw [abs_of_neg hrneg]
      have hunit : (-r * ‖x‖)⁻¹ • (r • x) = -(‖x‖⁻¹ • x) := by
        rw [smul_smul, ← neg_smul]; congr 1
        field_simp [hrneg.ne, hxpos.ne']
      rw [hunit]
      have ha : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hxpos.ne']
      have hneg := blochF_neg hd f hu0 hu1 h01 (‖x‖⁻¹ • x) ha
      have hFneg : blochF f u₀ u₁ (-(‖x‖⁻¹ • x)) =
          (f.toFun u₀ + f.toFun u₁) - blochF f u₀ u₁ (‖x‖⁻¹ • x) := by linarith
      rw [hFneg]
      ring
    · rw [abs_of_pos hrpos]
      have hunit : (r * ‖x‖)⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
        rw [smul_smul]; congr 1; field_simp [hrpos.ne', hxpos.ne']
      rw [hunit]; ring
  have hH_lin : ∀ x : Vec3,
      blochH f u₀ u₁ x = x 0 * blochH f u₀ u₁ e0R3 + x 1 * blochH f u₀ u₁ e1R3 +
        x 2 * blochH f u₀ u₁ e2R3 := by
    intro x
    have hx_dec : x = x 0 • e0R3 + (x 1 • e1R3 + x 2 • e2R3) := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [e0R3, e1R3, e2R3, mkR3]
    have h0_12 : inner ℝ (x 0 • e0R3) (x 1 • e1R3 + x 2 • e2R3) = 0 := by
      rw [inner_R3_eq]; simp [e0R3, e1R3, e2R3, mkR3]
    have h1_2 : inner ℝ (x 1 • e1R3) (x 2 • e2R3) = 0 := by
      rw [inner_R3_eq]; simp [e1R3, e2R3, mkR3]
    conv_lhs => rw [hx_dec]
    rw [blochH_ortho_add hd f hu0 hu1 h01 _ _ h0_12,
      blochH_ortho_add hd f hu0 hu1 h01 _ _ h1_2, hH_smul, hH_smul, hH_smul]
    ring
  have hHe2 : blochH f u₀ u₁ e2R3 = (f.toFun u₀ - f.toFun u₁) / 2 := by
    rw [hH_unit e2R3 norm_e2R3]
    have hFe2 : blochF f u₀ u₁ e2R3 = f.toFun u₀ := by
      have h1 := complexFrame_same_bloch hd f hu0 hu1 h01
        (blochLift e2R3).fst (blochLift e2R3).snd 1 0
        (blochLift_norm e2R3 norm_e2R3) (by simp)
        (by rw [blochLift_vec e2R3 norm_e2R3]; apply WithLp.ofLp_injective 2; funext i; fin_cases i <;> simp [blochVec, e2R3, mkR3])
      simpa [blochF] using h1
    rw [hFe2]; simp only [W₂]; ring
  have hHe0 : blochH f u₀ u₁ e0R3 =
      f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) - W₂ / 2 := by
    rw [hH_unit e0R3 norm_e0R3]
    congr 1
    let c0 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hc0 : ‖c0‖ ^ 2 + ‖c0‖ ^ 2 = 1 := by
      simp only [c0, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2),
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hbv : blochVec c0 c0 = e0R3 := by
      apply WithLp.ofLp_injective 2; funext i
      fin_cases i
      · change 2 * (star c0 * c0).re = 1
        simp only [c0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        linarith
      · change 2 * (star c0 * c0).im = 0
        simp [c0]
      · change ‖c0‖ ^ 2 - ‖c0‖ ^ 2 = 0; ring
    have h1 := complexFrame_same_bloch hd f hu0 hu1 h01
      (blochLift e0R3).fst (blochLift e0R3).snd c0 c0
      (blochLift_norm e0R3 norm_e0R3) hc0 (by rw [blochLift_vec e0R3 norm_e0R3, hbv])
    change blochF f u₀ u₁ e0R3 = f.toFun (c0 • (u₀ + u₁))
    simpa [blochF, c0, smul_add] using h1
  have hHe1 : blochH f u₀ u₁ e1R3 =
      f.toFun ((invSqrt2 : ℂ) • (u₀ + Complex.I • u₁)) - W₂ / 2 := by
    rw [hH_unit e1R3 norm_e1R3]
    congr 1
    let c0 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let c1 : ℂ := c0 * Complex.I
    have hc1 : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 := by
      simp only [c1, norm_mul, Complex.norm_I, mul_one, c0, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2),
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hbv : blochVec c0 c1 = e1R3 := by
      apply WithLp.ofLp_injective 2; funext i
      fin_cases i
      · change 2 * (star c0 * c1).re = 0
        simp [c0, c1]
      · change 2 * (star c0 * c1).im = 1
        simp only [c1, c0, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        linarith
      · change ‖c0‖ ^ 2 - ‖c1‖ ^ 2 = 0
        simp [c1]
    have h1 := complexFrame_same_bloch hd f hu0 hu1 h01
      (blochLift e1R3).fst (blochLift e1R3).snd c0 c1
      (blochLift_norm e1R3 norm_e1R3) hc1 (by rw [blochLift_vec e1R3 norm_e1R3, hbv])
    have hsm : c0 • u₀ + c1 • u₁ = c0 • (u₀ + Complex.I • u₁) := by
      simp only [c1, smul_add, smul_smul]
    rw [hsm] at h1
    exact h1
  intro z₀ z₁ hz
  let a := blochVec z₀ z₁
  have ha : ‖a‖ = 1 := by
    have h1 := blochVec_inner_eq z₀ z₁ z₀ z₁ hz hz
    have hself : star z₀ * z₀ + star z₁ * z₁ = 1 := by
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add,
        hz, Complex.ofReal_one]
    rw [hself, norm_one, one_pow, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg a]
  have hFz : f.toFun (z₀ • u₀ + z₁ • u₁) = blochF f u₀ u₁ a :=
    complexFrame_same_bloch hd f hu0 hu1 h01 z₀ z₁ (blochLift a).fst (blochLift a).snd hz
      (blochLift_norm a ha) (by rw [blochLift_vec a ha])
  have hHa := hH_lin a
  rw [hH_unit a ha, hHe0, hHe1, hHe2] at hHa
  simp only [a, blochVec, mkR3_zero, mkR3_one, mkR3_two] at hHa
  rw [hFz]
  simp only [a, blochVec]
  have hW : W₂ = f.toFun u₀ + f.toFun u₁ := rfl
  rw [hW] at hHa
  linear_combination hHa - ((f.toFun u₀ + f.toFun u₁) / 2) * hz

private theorem exists_orthonormal_pair_spanning (hd : 2 ≤ Fintype.card d)
    (x y : EuclideanSpace ℂ d) :
    ∃ (u₀ u₁ : EuclideanSpace ℂ d) (a₀ a₁ b₀ b₁ : ℂ),
      ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ inner ℂ u₀ u₁ = 0 ∧
      x = a₀ • u₀ + a₁ • u₁ ∧ y = b₀ • u₀ + b₁ • u₁ := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · let e := Fintype.equivFin d
      let k₀ : d := e.symm ⟨0, by omega⟩
      let k₁ : d := e.symm ⟨1, by omega⟩
      have hk01 : k₀ ≠ k₁ := fun h => by have := e.symm.injective h; simp at this
      let u₀ : EuclideanSpace ℂ d := EuclideanSpace.single k₀ 1
      let u₁ : EuclideanSpace ℂ d := EuclideanSpace.single k₁ 1
      have hu0 : ‖u₀‖ = 1 := norm_single_one k₀
      have hu1 : ‖u₁‖ = 1 := norm_single_one k₁
      have h01 : inner ℂ u₀ u₁ = 0 := by
        rw [inner_single_one]; simp [hk01]
      exact ⟨u₀, u₁, 0, 0, 0, 0, hu0, hu1, h01, by simp [hx], by simp [hy]⟩
    · let u₀ : EuclideanSpace ℂ d := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hu0 : ‖u₀‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      obtain ⟨k₀, b, hbk0⟩ := exists_onb_extending_one (by omega) hu0
      have hex : ∃ k₁ : d, k₁ ≠ k₀ := by
        let e := Fintype.equivFin d
        by_cases h : e.symm ⟨0, by omega⟩ = k₀
        · exact ⟨e.symm ⟨1, by omega⟩, fun h1 => by
            have := e.symm.injective (h1.trans h.symm); simp at this⟩
        · exact ⟨e.symm ⟨0, by omega⟩, h⟩
      obtain ⟨k₁, hk1⟩ := hex
      refine ⟨u₀, b k₁, 0, 0, (‖y‖ : ℂ), 0, hu0, b.orthonormal.1 k₁,
        by rw [← hbk0]; exact b.orthonormal.2 hk1.symm, by simp [hx], ?_⟩
      simp only [u₀, zero_smul, add_zero, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), Complex.ofReal_one, one_smul]
  · let u₀ : EuclideanSpace ℂ d := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu0 : ‖u₀‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hx_eq : x = (‖x‖ : ℂ) • u₀ := by
      simp only [u₀, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), Complex.ofReal_one, one_smul]
    let c : ℂ := inner ℂ u₀ y
    let y_perp : EuclideanSpace ℂ d := y - c • u₀
    have hy_orth : inner ℂ u₀ y_perp = 0 := by
      simp only [y_perp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu0, c]
      simp
    by_cases hyp : y_perp = 0
    · obtain ⟨k₀, b, hbk0⟩ := exists_onb_extending_one (by omega) hu0
      have hex : ∃ k₁ : d, k₁ ≠ k₀ := by
        let e := Fintype.equivFin d
        by_cases h : e.symm ⟨0, by omega⟩ = k₀
        · exact ⟨e.symm ⟨1, by omega⟩, fun h1 => by
            have := e.symm.injective (h1.trans h.symm); simp at this⟩
        · exact ⟨e.symm ⟨0, by omega⟩, h⟩
      obtain ⟨k₁, hk1⟩ := hex
      refine ⟨u₀, b k₁, (‖x‖ : ℂ), 0, c, 0, hu0, b.orthonormal.1 k₁,
        by rw [← hbk0]; exact b.orthonormal.2 hk1.symm, by rw [zero_smul, add_zero]; exact hx_eq, ?_⟩
      simp only [zero_smul, add_zero]
      exact sub_eq_zero.mp hyp
    · let u₁ : EuclideanSpace ℂ d := ((‖y_perp‖⁻¹ : ℝ) : ℂ) • y_perp
      have hu1 : ‖u₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y_perp)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hyp)]
      have h01 : inner ℂ u₀ u₁ = 0 := by rw [inner_smul_right, hy_orth, mul_zero]
      have hy_eq : y = c • u₀ + (‖y_perp‖ : ℂ) • u₁ := by
        simp only [u₁, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hyp), Complex.ofReal_one, one_smul, y_perp,
          add_sub_cancel]
      exact ⟨u₀, u₁, (‖x‖ : ℂ), 0, c, (‖y_perp‖ : ℂ), hu0, hu1, h01,
        by rw [zero_smul, add_zero]; exact hx_eq, hy_eq⟩

theorem gleason_frame_function (hd : 3 ≤ Fintype.card d) (f : ComplexFrameFunction d)
    (hw : f.weight = 1) :
    ∃! ρ : MState d, ∀ v : EuclideanSpace ℂ d, ‖v‖ = 1 →
      f.toFun v = (star v.ofLp ⬝ᵥ ρ.M.mat *ᵥ v.ofLp).re := by
  let Q : EuclideanSpace ℂ d → ℝ := fun v =>
    if v = 0 then 0 else ‖v‖ ^ 2 * f.toFun (((‖v‖⁻¹ : ℝ) : ℂ) • v)
  have hQ_unit : ∀ v : EuclideanSpace ℂ d, ‖v‖ = 1 → Q v = f.toFun v := by
    intro v hv
    have hne : v ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [Q, hne, ↓reduceIte, hv, one_pow, inv_one, Complex.ofReal_one, one_smul, one_mul]
  have hQ_smul : ∀ (c : ℂ) (v : EuclideanSpace ℂ d), Q (c • v) = ‖c‖ ^ 2 * Q v := by
    intro c v
    by_cases hc : c = 0
    · simp [Q, hc]
    by_cases hv : v = 0
    · simp [Q, hv]
    have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [Q, hcv, hv, ↓reduceIte, norm_smul, mul_pow]
    let ζ : ℂ := c / (‖c‖ : ℂ)
    have hζ : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
        div_self hcn.ne']
    have hunit : (((‖c‖ * ‖v‖)⁻¹ : ℝ) : ℂ) • (c • v) = ζ • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
      rw [smul_smul, smul_smul]; congr 1
      simp only [ζ, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hcn.ne', Complex.ofReal_ne_zero.mpr hvn.ne']
    have hv1 : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']
    rw [hunit, complexFrame_phase_invariant (by omega) f hv1 hζ]
    ring
  have hQ_span2 : ∀ {u₀ u₁ : EuclideanSpace ℂ d}, ‖u₀‖ = 1 → ‖u₁‖ = 1 → inner ℂ u₀ u₁ = 0 →
      ∃ (γ : ℂ), ∀ (z₀ z₁ : ℂ),
        Q (z₀ • u₀ + z₁ • u₁) =
          ‖z₀‖ ^ 2 * Q u₀ + ‖z₁‖ ^ 2 * Q u₁ + 2 * (star z₀ * z₁ * γ).re := by
    intro u₀ u₁ hu0 hu1 h01
    let cRe : ℝ := f.toFun ((invSqrt2 : ℂ) • (u₀ + u₁)) - (f.toFun u₀ + f.toFun u₁) / 2
    let cIm : ℝ := f.toFun ((invSqrt2 : ℂ) • (u₀ + Complex.I • u₁)) - (f.toFun u₀ + f.toFun u₁) / 2
    refine ⟨⟨cRe, -cIm⟩, fun z₀ z₁ => ?_⟩
    have h10 : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    have h00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu0]; simp
    have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; simp
    have hnorm : ‖z₀ • u₀ + z₁ • u₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 :=
      span2_norm_comb hu0 hu1 h01 z₀ z₁
    by_cases hz : z₀ = 0 ∧ z₁ = 0
    · simp [Q, hz.1, hz.2]
    · have hr2 : 0 < ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
        rcases not_and_or.mp hz with h | h
        · have : 0 < ‖z₀‖ := norm_pos_iff.mpr h; positivity
        · have : 0 < ‖z₁‖ := norm_pos_iff.mpr h; positivity
      let r : ℝ := Real.sqrt (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hr2
      have hrsq : r ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := Real.sq_sqrt hr2.le
      have hvec_ne : z₀ • u₀ + z₁ • u₁ ≠ 0 := by
        intro h0
        have : ‖z₀ • u₀ + z₁ • u₁‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow (by norm_num)]
        linarith
      have hvec_norm : ‖z₀ • u₀ + z₁ • u₁‖ = r := by nlinarith [norm_nonneg (z₀ • u₀ + z₁ • u₁)]
      let w₀ : ℂ := z₀ / (r : ℂ)
      let w₁ : ℂ := z₁ / (r : ℂ)
      have hw_sum : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 1 := by
        simp only [w₀, w₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
        field_simp [hr.ne']; linarith
      have hunit_eq : ((r⁻¹ : ℝ) : ℂ) • (z₀ • u₀ + z₁ • u₁) = w₀ • u₀ + w₁ • u₁ := by
        simp only [w₀, w₁, smul_add, smul_smul, div_eq_inv_mul, Complex.ofReal_inv]
      have hspan := complexFrame_span2_hermitian hd f hu0 hu1 h01 w₀ w₁ hw_sum
      simp only [Q, hvec_ne, ↓reduceIte, hvec_norm, hunit_eq, hQ_unit u₀ hu0, hQ_unit u₁ hu1]
      rw [hspan]
      have hw0n : r ^ 2 * ‖w₀‖ ^ 2 = ‖z₀‖ ^ 2 := by
        simp only [w₀, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
        field_simp [hr.ne']
      have hw1n : r ^ 2 * ‖w₁‖ ^ 2 = ‖z₁‖ ^ 2 := by
        simp only [w₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
        field_simp [hr.ne']
      have hwprod : ((r ^ 2 : ℝ) : ℂ) * (star w₀ * w₁) = star z₀ * z₁ := by
        have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        simp only [w₀, w₁, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
        calc (r : ℂ) ^ 2 * ((starRingEnd ℂ) z₀ / (r : ℂ) * (z₁ / (r : ℂ)))
          _ = ((r : ℂ) * (r : ℂ)⁻¹) * ((r : ℂ) * (r : ℂ)⁻¹) * ((starRingEnd ℂ) z₀ * z₁) := by
              simp only [div_eq_mul_inv]; ring
          _ = (starRingEnd ℂ) z₀ * z₁ := by rw [mul_inv_cancel₀ hrne, one_mul, one_mul]
      have hre : r ^ 2 * (star w₀ * w₁).re = (star z₀ * z₁).re := by
        have h := congrArg Complex.re hwprod
        rw [Complex.re_ofReal_mul] at h
        exact h
      have him : r ^ 2 * (star w₀ * w₁).im = (star z₀ * z₁).im := by
        have h := congrArg Complex.im hwprod
        rw [Complex.im_ofReal_mul] at h
        exact h
      have hmul_re : (star z₀ * z₁ * (⟨cRe, -cIm⟩ : ℂ)).re =
          (star z₀ * z₁).re * cRe + (star z₀ * z₁).im * cIm := by
        simp only [Complex.mul_re]; ring
      rw [hmul_re]
      change r ^ 2 * (‖w₀‖ ^ 2 * f.toFun u₀ + ‖w₁‖ ^ 2 * f.toFun u₁ +
          2 * (star w₀ * w₁).re * cRe + 2 * (star w₀ * w₁).im * cIm) = _
      linear_combination f.toFun u₀ * hw0n + f.toFun u₁ * hw1n + 2 * cRe * hre + 2 * cIm * him
  have hQ_para : ∀ x y : EuclideanSpace ℂ d, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y := by
    intro x y
    obtain ⟨u₀, u₁, a₀, a₁, b₀, b₁, hu0, hu1, h01, rfl, rfl⟩ :=
      exists_orthonormal_pair_spanning (by omega) x y
    obtain ⟨γ, hγ⟩ := hQ_span2 hu0 hu1 h01
    have hadd : (a₀ • u₀ + a₁ • u₁) + (b₀ • u₀ + b₁ • u₁) = (a₀ + b₀) • u₀ + (a₁ + b₁) • u₁ := by module
    have hsub : (a₀ • u₀ + a₁ • u₁) - (b₀ • u₀ + b₁ • u₁) = (a₀ - b₀) • u₀ + (a₁ - b₁) • u₁ := by module
    rw [hadd, hsub, hγ (a₀ + b₀) (a₁ + b₁), hγ (a₀ - b₀) (a₁ - b₁), hγ a₀ a₁, hγ b₀ b₁]
    have hnorm_p : ∀ z w : ℂ, ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      intro z w
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have hcross_p : (star (a₀ + b₀) * (a₁ + b₁) * γ).re + (star (a₀ - b₀) * (a₁ - b₁) * γ).re =
        2 * (star a₀ * a₁ * γ).re + 2 * (star b₀ * b₁ * γ).re := by
      rw [← Complex.add_re]
      have hid : star (a₀ + b₀) * (a₁ + b₁) * γ + star (a₀ - b₀) * (a₁ - b₁) * γ =
          2 * (star a₀ * a₁ * γ) + 2 * (star b₀ * b₁ * γ) := by
        rw [star_add, star_sub]; ring
      rw [hid, Complex.add_re, Complex.mul_re, Complex.mul_re]
      simp
    have h0 := hnorm_p a₀ b₀
    have h1 := hnorm_p a₁ b₁
    linear_combination Q u₀ * h0 + Q u₁ * h1 + 2 * hcross_p
  let R : EuclideanSpace ℂ d → EuclideanSpace ℂ d → ℝ := fun x y => (Q (x + y) - Q (x - y)) / 4
  have hR_self : ∀ x, R x x = Q x := by
    intro x
    have h2 : Q (x + x) = 4 * Q x := by
      have : x + x = (2 : ℂ) • x := by module
      rw [this, hQ_smul]; norm_num
    have h0 : Q (x - x) = 0 := by simp [Q]
    simp only [R, h2, h0]; ring
  have hR_comm : ∀ x y, R x y = R y x := by
    intro x y
    have hneg : Q (y - x) = Q (x - y) := by
      have : y - x = (-1 : ℂ) • (x - y) := by module
      rw [this, hQ_smul]; simp
    simp only [R, add_comm y x, hneg]
  have hR_add_left : ∀ x y z, R (x + y) z = R x z + R y z := by
    intro x y z
    have hmid : ∀ a b, R (a + b) z + R (a - b) z = 2 * R a z := by
      intro a b
      have h1 := hQ_para (a + z) b
      have h2 := hQ_para (a - z) b
      have e1 : a + z + b = a + b + z := by abel
      have e2 : a + z - b = a - b + z := by abel
      have e3 : a - z + b = a + b - z := by abel
      have e4 : a - z - b = a - b - z := by abel
      rw [e1, e2] at h1
      rw [e3, e4] at h2
      simp only [R]
      linarith
    have htwo : ∀ a, R (a + a) z = 2 * R a z := by
      intro a
      have h := hmid a a
      have h0 : R (a - a) z = 0 := by
        simp only [R, sub_self, zero_add, zero_sub]
        have hneg : Q (-z) = Q z := by
          have : -z = (-1 : ℂ) • z := by module
          rw [this, hQ_smul]; simp
        rw [hneg]; ring
      linarith
    have hhalf := hmid (((1 / 2 : ℝ) : ℂ) • (x + y)) (((1 / 2 : ℝ) : ℂ) • (x - y))
    have hsum1 : ((1 / 2 : ℝ) : ℂ) • (x + y) + ((1 / 2 : ℝ) : ℂ) • (x - y) = x := by
      rw [← smul_add]; have : (x + y) + (x - y) = (2 : ℂ) • x := by module
      rw [this, smul_smul]; norm_num
    have hsum2 : ((1 / 2 : ℝ) : ℂ) • (x + y) - ((1 / 2 : ℝ) : ℂ) • (x - y) = y := by
      rw [← smul_sub]; have : (x + y) - (x - y) = (2 : ℂ) • y := by module
      rw [this, smul_smul]; norm_num
    have hsum3 : ((1 / 2 : ℝ) : ℂ) • (x + y) + ((1 / 2 : ℝ) : ℂ) • (x + y) = x + y := by
      rw [← add_smul]; norm_num
    rw [hsum1, hsum2] at hhalf
    have ht := htwo (((1 / 2 : ℝ) : ℂ) • (x + y))
    rw [hsum3] at ht
    linarith
  have hR_add_right : ∀ x y z, R x (y + z) = R x y + R x z := by
    intro x y z
    rw [hR_comm, hR_add_left, hR_comm, hR_comm z x]
  have hR_zero_left : ∀ y, R 0 y = 0 := by
    intro y
    have := hR_add_left 0 0 y
    rw [add_zero] at this; linarith
  have hR_zero_right : ∀ x, R x 0 = 0 := by
    intro x; rw [hR_comm]; exact hR_zero_left x
  have hR_sum_left : ∀ (s : Finset d) (g : d → EuclideanSpace ℂ d) (y : EuclideanSpace ℂ d),
      R (∑ i ∈ s, g i) y = ∑ i ∈ s, R (g i) y := by
    intro s g y
    induction s using Finset.induction_on with
    | empty => simp [hR_zero_left]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hR_add_left, ih]
  have hR_sum_right : ∀ (s : Finset d) (x : EuclideanSpace ℂ d) (g : d → EuclideanSpace ℂ d),
      R x (∑ i ∈ s, g i) = ∑ i ∈ s, R x (g i) := by
    intro s x g
    rw [hR_comm, hR_sum_left]
    refine Finset.sum_congr rfl fun i _ => hR_comm _ _
  have hR_smul_complex : ∀ (z w : ℂ) (x y : EuclideanSpace ℂ d),
      R (z • x) (w • y) =
        (star z * w * (((R x y : ℝ) : ℂ) - Complex.I * ((R x (Complex.I • y) : ℝ) : ℂ))).re := by
    intro z w x y
    obtain ⟨u₀, u₁, a₀, a₁, b₀, b₁, hu0, hu1, h01, rfl, rfl⟩ :=
      exists_orthonormal_pair_spanning (by omega) x y
    obtain ⟨γ, hγ⟩ := hQ_span2 hu0 hu1 h01
    have hR_eval : ∀ (p₀ p₁ q₀ q₁ : ℂ),
        R (p₀ • u₀ + p₁ • u₁) (q₀ • u₀ + q₁ • u₁) =
          (star p₀ * q₀ * (Q u₀ : ℂ) + star p₁ * q₁ * (Q u₁ : ℂ) +
            star p₀ * q₁ * γ + star p₁ * q₀ * star γ).re := by
      intro p₀ p₁ q₀ q₁
      have hadd : (p₀ • u₀ + p₁ • u₁) + (q₀ • u₀ + q₁ • u₁) = (p₀ + q₀) • u₀ + (p₁ + q₁) • u₁ := by module
      have hsub : (p₀ • u₀ + p₁ • u₁) - (q₀ • u₀ + q₁ • u₁) = (p₀ - q₀) • u₀ + (p₁ - q₁) • u₁ := by module
      simp only [R]
      rw [hadd, hsub, hγ (p₀ + q₀) (p₁ + q₁), hγ (p₀ - q₀) (p₁ - q₁)]
      have hnorm_d : ∀ u v : ℂ, ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (star u * v).re := by
        intro u v
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hcross_d : (star (p₀ + q₀) * (p₁ + q₁) * γ).re - (star (p₀ - q₀) * (p₁ - q₁) * γ).re =
          2 * (star p₀ * q₁ * γ + star p₁ * q₀ * star γ).re := by
        rw [← Complex.sub_re]
        have h1 : star (p₀ + q₀) * (p₁ + q₁) * γ - star (p₀ - q₀) * (p₁ - q₁) * γ =
            2 * (star p₀ * q₁ * γ) + 2 * (star q₀ * p₁ * γ) := by
          rw [star_add, star_sub]; ring
        rw [h1, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.add_re]
        simp; ring
      have h0 := hnorm_d p₀ q₀
      have h1 := hnorm_d p₁ q₁
      have hr0 : (star p₀ * q₀ * (Q u₀ : ℂ)).re = (star p₀ * q₀).re * Q u₀ := by
        simp [Complex.mul_re]
      have hr1 : (star p₁ * q₁ * (Q u₁ : ℂ)).re = (star p₁ * q₁).re * Q u₁ := by
        simp [Complex.mul_re]
      rw [Complex.add_re] at hcross_d
      simp only [Complex.add_re, hr0, hr1]
      linear_combination (Q u₀ / 4) * h0 + (Q u₁ / 4) * h1 + (1 / 2) * hcross_d
    let C : ℂ := star a₀ * b₀ * (Q u₀ : ℂ) + star a₁ * b₁ * (Q u₁ : ℂ) +
      star a₀ * b₁ * γ + star a₁ * b₀ * star γ
    have hRxy : R (a₀ • u₀ + a₁ • u₁) (b₀ • u₀ + b₁ • u₁) = C.re := hR_eval a₀ a₁ b₀ b₁
    have hRxiy : R (a₀ • u₀ + a₁ • u₁) (Complex.I • (b₀ • u₀ + b₁ • u₁)) = -C.im := by
      have hsm : Complex.I • (b₀ • u₀ + b₁ • u₁) = (Complex.I * b₀) • u₀ + (Complex.I * b₁) • u₁ := by module
      rw [hsm, hR_eval]
      have heq : star a₀ * (Complex.I * b₀) * (Q u₀ : ℂ) + star a₁ * (Complex.I * b₁) * (Q u₁ : ℂ) +
          star a₀ * (Complex.I * b₁) * γ + star a₁ * (Complex.I * b₀) * star γ = Complex.I * C := by
        simp only [C]; ring
      rw [heq]; simp
    have hC_eq : ((R (a₀ • u₀ + a₁ • u₁) (b₀ • u₀ + b₁ • u₁) : ℝ) : ℂ) -
        Complex.I * ((R (a₀ • u₀ + a₁ • u₁) (Complex.I • (b₀ • u₀ + b₁ • u₁)) : ℝ) : ℂ) = C := by
      rw [hRxy, hRxiy]
      apply Complex.ext <;> simp
    rw [hC_eq]
    have hzx : z • (a₀ • u₀ + a₁ • u₁) = (z * a₀) • u₀ + (z * a₁) • u₁ := by module
    have hwy : w • (b₀ • u₀ + b₁ • u₁) = (w * b₀) • u₀ + (w * b₁) • u₁ := by module
    rw [hzx, hwy, hR_eval]
    congr 1
    simp only [C, star_mul']; ring
  let e : d → EuclideanSpace ℂ d := fun i => EuclideanSpace.single i 1
  let M : Matrix d d ℂ := Matrix.of fun j k =>
    ((R (e j) (e k) : ℝ) : ℂ) - Complex.I * ((R (e j) (Complex.I • e k) : ℝ) : ℂ)
  have hM_herm : M.IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, Complex.star_def,
      map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hre : R (e k) (e j) = R (e j) (e k) := hR_comm (e k) (e j)
    have him : R (e k) (Complex.I • e j) = -R (e j) (Complex.I • e k) := by
      have h2 := hR_smul_complex Complex.I (1 : ℂ) (e k) (e j)
      have h3 : R (Complex.I • e k) (e j) = R (e j) (Complex.I • e k) := hR_comm _ _
      rw [one_smul, h3] at h2
      have hre2 : (star Complex.I * (1 : ℂ) *
          (((R (e k) (e j) : ℝ) : ℂ) - Complex.I * ((R (e k) (Complex.I • e j) : ℝ) : ℂ))).re =
          -R (e k) (Complex.I • e j) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre2] at h2
      linarith
    rw [hre, him]
    push_cast; ring
  have hQ_eq_M : ∀ v : EuclideanSpace ℂ d, Q v = (star v.ofLp ⬝ᵥ M *ᵥ v.ofLp).re := by
    intro v
    have hv_dec : v = ∑ j : d, v.ofLp j • e j := by
      apply WithLp.ofLp_injective 2; funext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, e, single_ofLp_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [← hR_self v]
    conv_lhs => rw [hv_dec]
    rw [hR_sum_left]
    simp_rw [hR_sum_right, hR_smul_complex]
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun x => ?_⟩
    let v : EuclideanSpace ℂ d := WithLp.toLp 2 x
    have hre : 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
      have h1 := hQ_eq_M v
      change Q v = (star x ⬝ᵥ M *ᵥ x).re at h1
      rw [← h1]
      by_cases hv : v = 0
      · simp [Q, hv]
      · simp only [Q, hv, ↓reduceIte]
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
            inv_mul_cancel₀ hvn.ne']
        exact mul_nonneg (sq_nonneg _) (f.nonneg _ hu)
    have him : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
      simpa using hM_herm.im_star_dotProduct_mulVec_self x
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  let H : HermitianMat d ℂ := ⟨M, hM_herm⟩
  have hH_tr : H.trace = 1 := by
    have hstd : ∃ b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d), ∀ i : d, b i = e i := by
      have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
      have horth : Orthonormal ℂ ((Set.univ : Set d).domRestrict e) := by
        rw [orthonormal_iff_ite]
        intro ⟨i, _⟩ ⟨j, _⟩
        simpa only [Set.domRestrict_apply, e, Subtype.mk.injEq] using inner_single_one i j
      obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
      exact ⟨b, fun i => hb i trivial⟩
    obtain ⟨b, hb⟩ := hstd
    have hsum := f.basis_sum b
    rw [hw] at hsum
    change M.trace.re = 1
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    have hdiag : ∀ i : d, (M i i).re = f.toFun (b i) := fun i => by
      rw [hb i]
      have hei : ‖e i‖ = 1 := norm_single_one i
      have h1 : (M i i).re = R (e i) (e i) := by simp [M]
      rw [h1, hR_self, hQ_unit (e i) hei]
    simp_rw [hdiag]
    exact hsum
  let ρ : MState d := ⟨H, HermitianMat.zero_le_iff.mpr hM_psd, hH_tr⟩
  refine ⟨ρ, fun v hv => ?_, fun σ hσ => ?_⟩
  · rw [← hQ_unit v hv, hQ_eq_M v]; rfl
  · apply MState.ext
    apply HermitianMat.ext
    have hD_quad : ∀ x : d → ℂ, star x ⬝ᵥ (σ.M.mat - ρ.M.mat) *ᵥ x = 0 := by
      intro x
      have him : (star x ⬝ᵥ (σ.M.mat - ρ.M.mat) *ᵥ x).im = 0 := by
        simpa using (σ.M.H.sub ρ.M.H).im_star_dotProduct_mulVec_self x
      have hre : (star x ⬝ᵥ (σ.M.mat - ρ.M.mat) *ᵥ x).re = 0 := by
        by_cases hx : x = 0
        · simp [hx]
        · let v : EuclideanSpace ℂ d := WithLp.toLp 2 x
          have hvne : v ≠ 0 := fun h0 => hx (congrArg WithLp.ofLp h0)
          have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hvne
          let u : EuclideanSpace ℂ d := ((‖v‖⁻¹ : ℝ) : ℂ) • v
          have hu : ‖u‖ = 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
              inv_mul_cancel₀ hvn.ne']
          have h1 := hσ u hu
          have h2 : f.toFun u = (star u.ofLp ⬝ᵥ ρ.M.mat *ᵥ u.ofLp).re := by
            rw [← hQ_unit u hu, hQ_eq_M u]; rfl
          have hu_eq : (star u.ofLp ⬝ᵥ (σ.M.mat - ρ.M.mat) *ᵥ u.ofLp).re = 0 := by
            rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
            linarith
          have hx_eq : x = (‖v‖ : ℂ) • u.ofLp := by
            change v.ofLp = (‖v‖ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp)
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne', Complex.ofReal_one, one_smul]
          rw [hx_eq, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul, hu_eq, mul_zero]
      exact Complex.ext hre him
    have hD_herm : (σ.M.mat - ρ.M.mat).IsHermitian := σ.M.H.sub ρ.M.H
    have hev0 : ∀ k : d, hD_herm.eigenvalues k = 0 := fun k => by
      have hv := hD_quad (hD_herm.eigenvectorBasis k).ofLp
      have hnorm : star (hD_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hD_herm.eigenvectorBasis k).ofLp = 1 := by
        rw [← inner_C_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
          hD_herm.eigenvectorBasis.orthonormal.1 k]
        simp
      rw [hD_herm.mulVec_eigenvectorBasis k, dotProduct_smul, hnorm, Complex.real_smul, mul_one] at hv
      exact_mod_cast hv
    have hD0 : σ.M.mat - ρ.M.mat = 0 := by
      rw [hD_herm.spectral_theorem]
      have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hD_herm.eigenvalues : d → ℂ) = 0 := by
        ext i j; simp [Matrix.diagonal_apply, hev0]
      rw [hdiag0, map_zero]
    exact sub_eq_zero.mp hD0

private theorem projectionMeasure_map_zero (μ : ProjectionMeasure d) :
    μ.toFun Projector.zero = 0 := by
  have hmul : (Projector.zero (d := d)).val.mat * (Projector.zero (d := d)).val.mat = 0 := by
    simp [Projector.zero]
  have hadd := μ.map_add Projector.zero Projector.zero hmul
  have heq : Projector.add (Projector.zero (d := d)) Projector.zero hmul = Projector.zero :=
    Projector.ext (zero_add _)
  rw [heq] at hadd
  linarith

private theorem projectionMeasure_sum {ι : Type*} (μ : ProjectionMeasure d)
    (s : Finset ι) (P : ι → Projector d)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).val.mat * (P j).val.mat = 0)
    (Q : Projector d) (hQ : Q.val = ∑ i ∈ s, (P i).val) :
    μ.toFun Q = ∑ i ∈ s, μ.toFun (P i) := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    have hQ0 : Q = Projector.zero := Projector.ext (by simpa [Projector.zero] using hQ)
    rw [hQ0, projectionMeasure_map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    have hsum_idemp : (∑ i ∈ s, (P i).val) ^ 2 = ∑ i ∈ s, (P i).val := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_pow, sq, HermitianMat.mat_finset_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ s, (P i).val.mat * (P j).val.mat =
          if j = i then (P i).val.mat else 0 := fun j hj => by
        by_cases hij : j = i
        · rw [hij]
          simp only [↓reduceIte]
          simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (P i).idemp
        · simp only [hij, ↓reduceIte]
          exact horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) (Ne.symm hij)
      rw [Finset.sum_congr rfl hterm]
      simp [hi]
    let Qs : Projector d := ⟨∑ i ∈ s, (P i).val, hsum_idemp⟩
    have hPaQs : (P a).val.mat * Qs.val.mat = 0 := by
      change (P a).val.mat * (∑ i ∈ s, (P i).val).mat = 0
      rw [HermitianMat.mat_finset_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hQ_eq : Q = Projector.add (P a) Qs hPaQs := by
      apply Projector.ext
      rw [hQ, Finset.sum_insert ha]; rfl
    rw [hQ_eq, μ.map_add (P a) Qs hPaQs, Finset.sum_insert ha]
    congr 1
    exact ih (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij) Qs rfl

theorem gleason_born_rule (hd : 3 ≤ Fintype.card d) (μ : ProjectionMeasure d) :
    ∃! ρ : MState d, ∀ P : Projector d, μ.toFun P = (ρ.M.mat * P.val.mat).trace.re := by
  let f : ComplexFrameFunction d :=
    { toFun := fun v => if hv : ‖v‖ = 1 then μ.toFun (Projector.rankOne v hv) else 0
      weight := 1
      nonneg := fun v hv => by simp only [hv, ↓reduceDIte]; exact μ.nonneg _
      basis_sum := fun b => by
        have hP : ∀ i : d, ‖b i‖ = 1 := b.orthonormal.1
        have horth : ∀ i ∈ (Finset.univ : Finset d), ∀ j ∈ (Finset.univ : Finset d), i ≠ j →
            (Projector.rankOne (b i) (hP i)).val.mat * (Projector.rankOne (b j) (hP j)).val.mat = 0 :=
          fun i _ j _ hij => Projector.rankOne_mul_eq_zero (hP i) (hP j) (b.orthonormal.2 hij)
        have hsum1 : (Projector.one (d := d)).val =
            ∑ i : d, (Projector.rankOne (b i) (hP i)).val := by
          apply HermitianMat.ext
          rw [HermitianMat.mat_finset_sum]
          ext r c
          rw [Matrix.sum_apply]
          have hrepr := b.sum_repr (EuclideanSpace.single c (1 : ℂ))
          have hcoord := congrFun (congrArg WithLp.ofLp hrepr) r
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right] at hcoord
          change (1 : Matrix d d ℂ) r c = ∑ i : d, (b i).ofLp r * star ((b i).ofLp c)
          have h1 : (1 : Matrix d d ℂ) r c = (EuclideanSpace.single c (1 : ℂ) : EuclideanSpace ℂ d).ofLp r := by
            rw [Matrix.one_apply, single_ofLp_apply]
          rw [h1, ← hcoord]
          refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
        have h := projectionMeasure_sum μ Finset.univ (fun i => Projector.rankOne (b i) (hP i))
          horth Projector.one hsum1
        rw [μ.map_one] at h
        conv_rhs => rw [h]
        refine Finset.sum_congr rfl fun i _ => by simp only [hP i, ↓reduceDIte] }
  obtain ⟨ρ, hρ, huniq⟩ := gleason_frame_function hd f rfl
  have hrep : ∀ P : Projector d, μ.toFun P = (ρ.M.mat * P.val.mat).trace.re := by
    intro P
    have hPsq : P.val.mat * P.val.mat = P.val.mat := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P.idemp
    have hev01 : ∀ i : d, P.val.H.eigenvalues i = 0 ∨ P.val.H.eigenvalues i = 1 := by
      intro i
      let vi := (P.val.H.eigenvectorBasis i).ofLp
      have h1 : P.val.mat.mulVec vi = (P.val.H.eigenvalues i : ℂ) • vi :=
        P.val.H.mulVec_eigenvectorBasis i
      have h2 : (P.val.mat * P.val.mat).mulVec vi =
          ((P.val.H.eigenvalues i ^ 2 : ℝ) : ℂ) • vi := by
        rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
        congr 1; push_cast; ring
      rw [hPsq, h1] at h2
      have hne : vi ≠ 0 := fun h0 =>
        P.val.H.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
      have hsub : (((P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i : ℝ) : ℂ)) • vi = 0 := by
        rw [Complex.ofReal_sub, sub_smul, h2, sub_self]
      have hsc0 : P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i = 0 := by
        rcases smul_eq_zero.mp hsub with hc | hv0
        · exact Complex.ofReal_eq_zero.mp hc
        · exact absurd hv0 hne
      have hfac : P.val.H.eigenvalues i * (P.val.H.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    let s : Finset d := Finset.univ.filter (fun i => P.val.H.eigenvalues i = 1)
    let eb := P.val.H.eigenvectorBasis
    have heb_norm : ∀ i : d, ‖eb i‖ = 1 := eb.orthonormal.1
    have hP_sum : P.val = ∑ i ∈ s, (Projector.rankOne (eb i) (heb_norm i)).val := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      have hspec : P.val.mat = P.val.H.eigenvectorUnitary.val *
          Matrix.diagonal (fun i => (P.val.H.eigenvalues i : ℂ)) *
          P.val.H.eigenvectorUnitary.valᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          P.val.H.spectral_theorem
      rw [hspec]
      ext r c
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hev01 i with h0 | h1
      · simp [h0]
      · simp only [h1, ↓reduceIte, Complex.ofReal_one, mul_one]
        rfl
    have horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (Projector.rankOne (eb i) (heb_norm i)).val.mat *
          (Projector.rankOne (eb j) (heb_norm j)).val.mat = 0 :=
      fun i _ j _ hij => Projector.rankOne_mul_eq_zero (heb_norm i) (heb_norm j) (eb.orthonormal.2 hij)
    rw [projectionMeasure_sum μ s (fun i => Projector.rankOne (eb i) (heb_norm i)) horth P hP_sum]
    have hterm : ∀ i ∈ s, μ.toFun (Projector.rankOne (eb i) (heb_norm i)) =
        (ρ.M.mat * (Projector.rankOne (eb i) (heb_norm i)).val.mat).trace.re := fun i _ => by
      have h1 := hρ (eb i) (heb_norm i)
      simp only [f, heb_norm i, ↓reduceDIte] at h1
      rw [h1, ← trace_mul_vecMulVec ρ.M.mat (eb i).ofLp]
      rfl
    rw [Finset.sum_congr rfl hterm]
    rw [hP_sum, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine ⟨ρ, hrep, fun σ hσ => huniq σ fun v hv => ?_⟩
  have h1 := hσ (Projector.rankOne v hv)
  simp only [f, hv, ↓reduceDIte]
  rw [h1]
  have htr : (σ.M.mat * (Projector.rankOne v hv).val.mat).trace =
      star v.ofLp ⬝ᵥ σ.M.mat *ᵥ v.ofLp := trace_mul_vecMulVec σ.M.mat v.ofLp
  rw [htr]

theorem gleason_born_rule_dim_ge_three (n : ℕ) (μ : ProjectionMeasure (Fin (n + 3))) :
    ∃! ρ : MState (Fin (n + 3)),
      ∀ P : Projector (Fin (n + 3)), μ.toFun P = (ρ.M.mat * P.val.mat).trace.re :=
  gleason_born_rule (by simp) μ

theorem gleason_bijection (hd : 3 ≤ Fintype.card d) :
    Function.Bijective (bornProjectionMeasure (d := d)) := by
  constructor
  · intro ρ₁ ρ₂ h
    obtain ⟨ρ, _, huniq⟩ := gleason_born_rule hd (bornProjectionMeasure ρ₁)
    have h1 : ρ₁ = ρ := huniq ρ₁ (fun _ => rfl)
    have h2 : ρ₂ = ρ := huniq ρ₂ (fun P => congrFun (congrArg ProjectionMeasure.toFun h) P)
    exact h1.trans h2.symm
  · intro μ
    obtain ⟨ρ, hρ, _⟩ := gleason_born_rule hd μ
    exact ⟨ρ, ProjectionMeasure.ext fun P => (hρ P).symm⟩

end ComplexLift

section DimTwoSharpnessAndQutritWitness

def cubicFrameDimTwo : ComplexFrameFunction (Fin 2) where
  toFun v := (1 + (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2) ^ 3) / 2
  weight := 1
  nonneg v hv := by
    have hv2 : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_two] at h
      exact h.symm
    have hz1 : -1 ≤ ‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2 := by nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]
    have hz2 : ‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]
    nlinarith [sq_nonneg (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2)]
  basis_sum b := by
    have hU := b.toMatrix_orthonormalBasis_mem_unitary (EuclideanSpace.basisFun (Fin 2) ℂ)
    have hrow : ∀ r : Fin 2, ‖(b 0).ofLp r‖ ^ 2 + ‖(b 1).ofLp r‖ ^ 2 = 1 := by
      intro r
      have h1 := b.sum_sq_norm_inner_right (EuclideanSpace.single r (1 : ℂ))
      have hsr : ‖(EuclideanSpace.single r (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_single_one r, one_pow]
      rw [hsr, Fin.sum_univ_two] at h1
      have hin : ∀ j : Fin 2, ‖inner ℂ (b j) (EuclideanSpace.single r (1 : ℂ))‖ = ‖(b j).ofLp r‖ := fun j => by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hin 0, hin 1] at h1
      exact h1
    have h0 := hrow 0
    have h1 := hrow 1
    rw [Fin.sum_univ_two]
    have hneg : ‖(b 1).ofLp 0‖ ^ 2 - ‖(b 1).ofLp 1‖ ^ 2 = -(‖(b 0).ofLp 0‖ ^ 2 - ‖(b 0).ofLp 1‖ ^ 2) := by
      linarith
    rw [hneg]
    ring

open Classical in
def cubicProjMeasureDimTwo : ProjectionMeasure (Fin 2) where
  toFun P :=
    if P.val = 0 then 0
    else if P.val = 1 then 1
    else (1 + ((P.val.mat 0 0).re - (P.val.mat 1 1).re) ^ 3) / 2
  nonneg P := by
    split_ifs with h0 h1
    · exact le_refl 0
    · exact zero_le_one
    · have htr1 : P.val.trace = 1 := by
        have hPsq : P.val.mat * P.val.mat = P.val.mat := by
          simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P.idemp
        have hev01 : ∀ i : Fin 2, P.val.H.eigenvalues i = 0 ∨ P.val.H.eigenvalues i = 1 := by
          intro i
          let vi := (P.val.H.eigenvectorBasis i).ofLp
          have h1' : P.val.mat.mulVec vi = (P.val.H.eigenvalues i : ℂ) • vi :=
            P.val.H.mulVec_eigenvectorBasis i
          have h2' : (P.val.mat * P.val.mat).mulVec vi = ((P.val.H.eigenvalues i ^ 2 : ℝ) : ℂ) • vi := by
            rw [← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, h1', smul_smul]; congr 1; push_cast; ring
          rw [hPsq, h1'] at h2'
          have hne : vi ≠ 0 := fun hz =>
            P.val.H.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 hz)
          have hsub : (((P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i : ℝ) : ℂ)) • vi = 0 := by
            rw [Complex.ofReal_sub, sub_smul, h2', sub_self]
          have hsc : P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i = 0 := by
            rcases smul_eq_zero.mp hsub with hc | hv0
            · exact Complex.ofReal_eq_zero.mp hc
            · exact absurd hv0 hne
          rcases mul_eq_zero.mp (show P.val.H.eigenvalues i * (P.val.H.eigenvalues i - 1) = 0 by linarith) with hz | ho
          · exact Or.inl hz
          · exact Or.inr (by linarith)
        have hsum : P.val.trace = P.val.H.eigenvalues 0 + P.val.H.eigenvalues 1 := by
          rw [← HermitianMat.sum_eigenvalues_eq_trace, Fin.sum_univ_two]
        rcases hev01 0 with h00 | h01 <;> rcases hev01 1 with h10 | h11
        · exfalso; apply h0; apply HermitianMat.ext
          rw [P.val.H.spectral_theorem]
          have hd0 : Matrix.diagonal (RCLike.ofReal ∘ P.val.H.eigenvalues : Fin 2 → ℂ) = 0 := by
            ext i j; fin_cases i <;> simp [Matrix.diagonal_apply, h00, h10]
          rw [hd0, map_zero]; rfl
        · linarith
        · linarith
        · exfalso; apply h1; apply HermitianMat.ext
          rw [P.val.H.spectral_theorem]
          have hd1 : Matrix.diagonal (RCLike.ofReal ∘ P.val.H.eigenvalues : Fin 2 → ℂ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
          rw [hd1, map_one]; rfl
      have hd0 : 0 ≤ (P.val.mat 0 0).re := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp P.nonneg)).2
          (Pi.single 0 (1 : ℂ))
        have heq : star (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ⬝ᵥ P.val.mat *ᵥ Pi.single 0 (1 : ℂ) = P.val.mat 0 0 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [heq] at h
        exact (Complex.nonneg_iff.mp h).1
      have hd1 : 0 ≤ (P.val.mat 1 1).re := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp P.nonneg)).2
          (Pi.single 1 (1 : ℂ))
        have heq : star (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ⬝ᵥ P.val.mat *ᵥ Pi.single 1 (1 : ℂ) = P.val.mat 1 1 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [heq] at h
        exact (Complex.nonneg_iff.mp h).1
      have hdsum : (P.val.mat 0 0).re + (P.val.mat 1 1).re = 1 := by
        have : P.val.trace = (P.val.mat 0 0).re + (P.val.mat 1 1).re := by
          simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        linarith
      nlinarith [sq_nonneg ((P.val.mat 0 0).re - (P.val.mat 1 1).re)]
  map_one := by
    have h10 : (1 : HermitianMat (Fin 2) ℂ) ≠ 0 := by
      intro h
      have := congrFun₂ (congrArg HermitianMat.mat h) 0 0
      simp at this
    simp [Projector.one, h10]
  map_add P₁ P₂ hmul := by
    have htr_cases : ∀ P : Projector (Fin 2),
        (P.val = 0 ∧ P.val.trace = 0) ∨ (P.val = 1 ∧ P.val.trace = 2) ∨
        (P.val ≠ 0 ∧ P.val ≠ 1 ∧ P.val.trace = 1) := by
      intro P
      have hPsq : P.val.mat * P.val.mat = P.val.mat := by
        simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat P.idemp
      have hev01 : ∀ i : Fin 2, P.val.H.eigenvalues i = 0 ∨ P.val.H.eigenvalues i = 1 := by
        intro i
        let vi := (P.val.H.eigenvectorBasis i).ofLp
        have h1' : P.val.mat.mulVec vi = (P.val.H.eigenvalues i : ℂ) • vi :=
          P.val.H.mulVec_eigenvectorBasis i
        have h2' : (P.val.mat * P.val.mat).mulVec vi = ((P.val.H.eigenvalues i ^ 2 : ℝ) : ℂ) • vi := by
          rw [← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, h1', smul_smul]; congr 1; push_cast; ring
        rw [hPsq, h1'] at h2'
        have hne : vi ≠ 0 := fun hz =>
          P.val.H.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 hz)
        have hsub : (((P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i : ℝ) : ℂ)) • vi = 0 := by
          rw [Complex.ofReal_sub, sub_smul, h2', sub_self]
        have hsc : P.val.H.eigenvalues i ^ 2 - P.val.H.eigenvalues i = 0 := by
          rcases smul_eq_zero.mp hsub with hc | hv0
          · exact Complex.ofReal_eq_zero.mp hc
          · exact absurd hv0 hne
        rcases mul_eq_zero.mp (show P.val.H.eigenvalues i * (P.val.H.eigenvalues i - 1) = 0 by linarith) with hz | ho
        · exact Or.inl hz
        · exact Or.inr (by linarith)
      have hsum : P.val.trace = P.val.H.eigenvalues 0 + P.val.H.eigenvalues 1 := by
        rw [← HermitianMat.sum_eigenvalues_eq_trace, Fin.sum_univ_two]
      rcases hev01 0 with h00 | h01 <;> rcases hev01 1 with h10 | h11
      · left; refine ⟨?_, by linarith⟩
        apply HermitianMat.ext; rw [P.val.H.spectral_theorem]
        have hd0 : Matrix.diagonal (RCLike.ofReal ∘ P.val.H.eigenvalues : Fin 2 → ℂ) = 0 := by
          ext i j; fin_cases i <;> simp [Matrix.diagonal_apply, h00, h10]
        rw [hd0, map_zero]; rfl
      · right; right
        have htr : P.val.trace = 1 := by linarith
        refine ⟨fun h => by rw [h, HermitianMat.trace_zero] at htr; norm_num at htr,
          fun h => by rw [h, HermitianMat.trace_one, Fintype.card_fin] at htr; norm_num at htr, htr⟩
      · right; right
        have htr : P.val.trace = 1 := by linarith
        refine ⟨fun h => by rw [h, HermitianMat.trace_zero] at htr; norm_num at htr,
          fun h => by rw [h, HermitianMat.trace_one, Fintype.card_fin] at htr; norm_num at htr, htr⟩
      · right; left; refine ⟨?_, by linarith⟩
        apply HermitianMat.ext; rw [P.val.H.spectral_theorem]
        have hd1 : Matrix.diagonal (RCLike.ofReal ∘ P.val.H.eigenvalues : Fin 2 → ℂ) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
        rw [hd1, map_one]; rfl
    have hsum_le : (Projector.add P₁ P₂ hmul).val.trace ≤ 2 := by
      have hle := (Projector.add P₁ P₂ hmul).le_one
      have hnn : 0 ≤ ((1 : HermitianMat (Fin 2) ℂ) - (Projector.add P₁ P₂ hmul).val).trace :=
        HermitianMat.trace_nonneg (sub_nonneg.mpr hle)
      rw [HermitianMat.trace_sub, HermitianMat.trace_one, Fintype.card_fin] at hnn
      simp only [Nat.cast_ofNat] at hnn
      linarith
    have htr_add : (Projector.add P₁ P₂ hmul).val.trace = P₁.val.trace + P₂.val.trace :=
      HermitianMat.trace_add P₁.val P₂.val
    rcases htr_cases P₁ with ⟨h1z, h1t⟩ | ⟨h1o, h1t⟩ | ⟨h1nz, h1no, h1t⟩
    · simp only [Projector.add, h1z, zero_add, ↓reduceIte]
    · rcases htr_cases P₂ with ⟨h2z, _⟩ | ⟨_, h2t⟩ | ⟨_, _, h2t⟩
      · simp only [Projector.add, h2z, add_zero, ↓reduceIte]
      · linarith
      · linarith
    · rcases htr_cases P₂ with ⟨h2z, _⟩ | ⟨_, h2t⟩ | ⟨h2nz, h2no, h2t⟩
      · simp only [Projector.add, h2z, add_zero, ↓reduceIte]
      · linarith
      · have hsum_one : P₁.val + P₂.val = 1 := by
          rcases htr_cases (Projector.add P₁ P₂ hmul) with ⟨_, ht⟩ | ⟨ho, _⟩ | ⟨_, _, ht⟩
          · linarith
          · exact ho
          · linarith
        have h10 : (1 : HermitianMat (Fin 2) ℂ) ≠ 0 := by
          intro h; have := congrFun₂ (congrArg HermitianMat.mat h) 0 0; simp at this
        have hdiag0 : (P₁.val.mat 0 0).re + (P₂.val.mat 0 0).re = 1 := by
          have := congrArg Complex.re (congrFun₂ (congrArg HermitianMat.mat hsum_one) 0 0)
          simpa using this
        have hdiag1 : (P₁.val.mat 1 1).re + (P₂.val.mat 1 1).re = 1 := by
          have := congrArg Complex.re (congrFun₂ (congrArg HermitianMat.mat hsum_one) 1 1)
          simpa using this
        have hneg : (P₂.val.mat 0 0).re - (P₂.val.mat 1 1).re =
            -((P₁.val.mat 0 0).re - (P₁.val.mat 1 1).re) := by linarith
        simp only [Projector.add, hsum_one, h10, ↓reduceIte, h1nz, h1no, h2nz, h2no, hneg]
        ring

theorem gleason_fails_dim_two :
    (¬ ∃ T : HermitianMat (Fin 2) ℂ, ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 →
      cubicFrameDimTwo.toFun v = (star v.ofLp ⬝ᵥ T.mat *ᵥ v.ofLp).re) ∧
    (¬ ∃ ρ : MState (Fin 2), ∀ P : Projector (Fin 2),
      cubicProjMeasureDimTwo.toFun P = (ρ.M.mat * P.val.mat).trace.re) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let vPos : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
  let vNeg : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)]
  have he0 : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
    nlinarith [norm_nonneg e₀]
  have he1 : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₁, Fin.sum_univ_two]
    nlinarith [norm_nonneg e₁]
  have hvp : ‖vPos‖ = 1 := by
    have hsq : ‖vPos‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [vPos]
      norm_num
      rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg vPos]
  have hvm : ‖vNeg‖ = 1 := by
    have hsq : ‖vNeg‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [vNeg]
      norm_num
      rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg vNeg]
  have hquad_avg : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
      (star vPos.ofLp ⬝ᵥ T *ᵥ vPos.ofLp).re + (star vNeg.ofLp ⬝ᵥ T *ᵥ vNeg.ofLp).re =
        (3 / 2 : ℝ) * (T 0 0).re + (1 / 2 : ℝ) * (T 1 1).re := by
    intro T
    simp only [vPos, vNeg, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination ((T 0 0).re / 2) * h3
  have hcub_e0 : cubicFrameDimTwo.toFun e₀ = 1 := by simp [cubicFrameDimTwo, e₀]
  have hcub_e1 : cubicFrameDimTwo.toFun e₁ = 0 := by simp [cubicFrameDimTwo, e₁]; norm_num
  have hcub_vp : cubicFrameDimTwo.toFun vPos = 9 / 16 := by
    simp only [cubicFrameDimTwo, vPos]
    norm_num
    rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcub_vm : cubicFrameDimTwo.toFun vNeg = 9 / 16 := by
    simp only [cubicFrameDimTwo, vNeg]
    norm_num
    rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rintro ⟨T, hT⟩
    have h0 := hT e₀ he0
    have h1 := hT e₁ he1
    have hp := hT vPos hvp
    have hm := hT vNeg hvm
    rw [hcub_e0] at h0
    rw [hcub_e1] at h1
    rw [hcub_vp] at hp
    rw [hcub_vm] at hm
    have he0_val : (star e₀.ofLp ⬝ᵥ T.mat *ᵥ e₀.ofLp).re = (T.mat 0 0).re := by
      simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have he1_val : (star e₁.ofLp ⬝ᵥ T.mat *ᵥ e₁.ofLp).re = (T.mat 1 1).re := by
      simp [e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [he0_val] at h0
    rw [he1_val] at h1
    have havg := hquad_avg T.mat
    linarith
  · rintro ⟨ρ, hρ⟩
    have hrank_val : ∀ (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1),
        cubicProjMeasureDimTwo.toFun (Projector.rankOne v hv) = cubicFrameDimTwo.toFun v := by
      intro v hv
      have htr : (Projector.rankOne v hv).val.trace = 1 := by
        change (Matrix.vecMulVec v.ofLp (star v.ofLp)).trace.re = 1
        rw [Matrix.trace_vecMulVec, dotProduct_comm, ← inner_C_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hv]
        simp
      have hnz : (Projector.rankOne v hv).val ≠ 0 := fun h => by
        rw [h, HermitianMat.trace_zero] at htr; norm_num at htr
      have hno : (Projector.rankOne v hv).val ≠ 1 := fun h => by
        rw [h, HermitianMat.trace_one, Fintype.card_fin] at htr; norm_num at htr
      have h00 : ((Projector.rankOne v hv).val.mat 0 0).re = ‖v.ofLp 0‖ ^ 2 := by
        change (v.ofLp 0 * star (v.ofLp 0)).re = ‖v.ofLp 0‖ ^ 2
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h11 : ((Projector.rankOne v hv).val.mat 1 1).re = ‖v.ofLp 1‖ ^ 2 := by
        change (v.ofLp 1 * star (v.ofLp 1)).re = ‖v.ofLp 1‖ ^ 2
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [cubicProjMeasureDimTwo, hnz, hno, ↓reduceIte, h00, h11, cubicFrameDimTwo]
    have htr_rank : ∀ (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1),
        (ρ.M.mat * (Projector.rankOne v hv).val.mat).trace =
          star v.ofLp ⬝ᵥ ρ.M.mat *ᵥ v.ofLp := fun v _ => trace_mul_vecMulVec ρ.M.mat v.ofLp
    have h0 := hρ (Projector.rankOne e₀ he0)
    have h1 := hρ (Projector.rankOne e₁ he1)
    have hp := hρ (Projector.rankOne vPos hvp)
    have hm := hρ (Projector.rankOne vNeg hvm)
    rw [hrank_val, hcub_e0, htr_rank] at h0
    rw [hrank_val, hcub_e1, htr_rank] at h1
    rw [hrank_val, hcub_vp, htr_rank] at hp
    rw [hrank_val, hcub_vm, htr_rank] at hm
    have he0_val : (star e₀.ofLp ⬝ᵥ ρ.M.mat *ᵥ e₀.ofLp).re = (ρ.M.mat 0 0).re := by
      simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have he1_val : (star e₁.ofLp ⬝ᵥ ρ.M.mat *ᵥ e₁.ofLp).re = (ρ.M.mat 1 1).re := by
      simp [e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [he0_val] at h0
    rw [he1_val] at h1
    have havg := hquad_avg ρ.M.mat
    linarith

private def qutritCoherentMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), (1 / 4 : ℂ), 0; (1 / 4 : ℂ), (1 / 4 : ℂ), 0; 0, 0, (1 / 4 : ℂ)]

private theorem qutritCoherentMatrix_isHermitian : qutritCoherentMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qutritCoherentMatrix, Matrix.conjTranspose_apply]

private theorem qutritCoherentMatrix_posSemidef : qutritCoherentMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨qutritCoherentMatrix_isHermitian, fun x => ?_⟩
  have hid : star x ⬝ᵥ qutritCoherentMatrix *ᵥ x =
      ((1 / 4 : ℝ) : ℂ) * (star (x 0) * x 0) +
        ((1 / 4 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) +
        ((1 / 4 : ℝ) : ℂ) * (star (x 2) * x 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, qutritCoherentMatrix, star_add]
    ring
  rw [hid]
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0)))
      (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0 + x 1))))
    (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 2)))

def qutritCoherentState : MState (Fin 3) where
  M := ⟨qutritCoherentMatrix, qutritCoherentMatrix_isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr qutritCoherentMatrix_posSemidef
  tr := by
    change qutritCoherentMatrix.trace.re = 1
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, qutritCoherentMatrix]
    norm_num

private def qutritPlusMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ), 0; (1 / 2 : ℂ), (1 / 2 : ℂ), 0; 0, 0, 0]

private theorem qutritPlusMatrix_isHermitian : qutritPlusMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qutritPlusMatrix, Matrix.conjTranspose_apply]

def qutritPlusProjector : Projector (Fin 3) where
  val := ⟨qutritPlusMatrix, qutritPlusMatrix_isHermitian⟩
  idemp := by
    apply HermitianMat.ext
    change qutritPlusMatrix ^ 2 = qutritPlusMatrix
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, qutritPlusMatrix] <;> norm_num

theorem qutrit_gleason_positive_witness :
    ∃ (μ : ProjectionMeasure (Fin 3)) (ρ : MState (Fin 3)),
      (∀ P : Projector (Fin 3), μ.toFun P = (ρ.M.mat * P.val.mat).trace.re) ∧
      (∀ σ : MState (Fin 3),
        (∀ P : Projector (Fin 3), μ.toFun P = (σ.M.mat * P.val.mat).trace.re) → σ = ρ) ∧
      ρ.M.mat 0 1 ≠ 0 ∧
      ρ.M.mat 0 0 ≠ ρ.M.mat 1 1 ∧
      μ.toFun qutritPlusProjector = 5 / 8 := by
  let μ : ProjectionMeasure (Fin 3) := bornProjectionMeasure qutritCoherentState
  obtain ⟨ρ, hρ, huniq⟩ := gleason_born_rule (by simp) μ
  have heq : ρ = qutritCoherentState := (huniq qutritCoherentState (fun _ => rfl)).symm
  refine ⟨μ, ρ, hρ, huniq, ?_, ?_, ?_⟩
  · rw [heq]; change (1 / 4 : ℂ) ≠ 0; norm_num
  · rw [heq]; change (1 / 2 : ℂ) ≠ (1 / 4 : ℂ); norm_num
  · change (qutritCoherentMatrix * qutritPlusMatrix).trace.re = 5 / 8
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      qutritCoherentMatrix, qutritPlusMatrix]
    norm_num

def squaredProjFunctional (P : Projector (Fin 3)) : ℝ :=
  ((1 / 3 : ℝ) * P.val.trace) ^ 2

theorem nonadditive_proj_breaks_gleason :
    (∀ P : Projector (Fin 3), 0 ≤ squaredProjFunctional P) ∧
    squaredProjFunctional Projector.zero = 0 ∧
    squaredProjFunctional Projector.one = 1 ∧
    (∀ P₁ P₂ : Projector (Fin 3), P₁.val ≤ P₂.val →
      squaredProjFunctional P₁ ≤ squaredProjFunctional P₂) ∧
    (∀ P : Projector (Fin 3), squaredProjFunctional P ≤ 1) ∧
    (¬ ∃ ρ : MState (Fin 3), ∀ P : Projector (Fin 3),
      squaredProjFunctional P = (ρ.M.mat * P.val.mat).trace.re) := by
  have hzero : squaredProjFunctional Projector.zero = 0 := by
    simp [squaredProjFunctional, Projector.zero]
  have hone : squaredProjFunctional Projector.one = 1 := by
    simp [squaredProjFunctional, Projector.one]
  have hmono : ∀ P₁ P₂ : Projector (Fin 3), P₁.val ≤ P₂.val →
      squaredProjFunctional P₁ ≤ squaredProjFunctional P₂ := by
    intro P₁ P₂ hle
    have htr : P₁.val.trace ≤ P₂.val.trace := by
      have h0 : 0 ≤ (P₂.val - P₁.val).trace := HermitianMat.trace_nonneg (sub_nonneg.mpr hle)
      rw [HermitianMat.trace_sub] at h0; linarith
    have hnn1 : 0 ≤ (1 / 3 : ℝ) * P₁.val.trace :=
      mul_nonneg (by norm_num) (HermitianMat.trace_nonneg P₁.nonneg)
    have hnn2 : 0 ≤ (1 / 3 : ℝ) * P₂.val.trace :=
      mul_nonneg (by norm_num) (HermitianMat.trace_nonneg P₂.nonneg)
    unfold squaredProjFunctional
    nlinarith
  refine ⟨fun _ => sq_nonneg _, hzero, hone, hmono,
    fun P => (hmono P Projector.one P.le_one).trans hone.le, ?_⟩
  rintro ⟨ρ, hρ⟩
  let e : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun i => EuclideanSpace.single i 1
  have he : ∀ i : Fin 3, ‖e i‖ = 1 := fun i => norm_single_one i
  have htr1 : ∀ i : Fin 3, (Projector.rankOne (e i) (he i)).val.trace = 1 := fun i => by
    change (Matrix.vecMulVec (e i).ofLp (star (e i).ofLp)).trace.re = 1
    rw [Matrix.trace_vecMulVec, dotProduct_comm, ← inner_C_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, he i]
    simp
  have hval : ∀ i : Fin 3, (ρ.M.mat i i).re = 1 / 9 := fun i => by
    have h1 := hρ (Projector.rankOne (e i) (he i))
    simp only [squaredProjFunctional, htr1 i] at h1
    have h2 : (ρ.M.mat * (Projector.rankOne (e i) (he i)).val.mat).trace = ρ.M.mat i i := by
      change (ρ.M.mat * Matrix.vecMulVec (e i).ofLp (star (e i).ofLp)).trace = ρ.M.mat i i
      rw [trace_mul_vecMulVec]
      simp only [e, dotProduct, Matrix.mulVec, Pi.star_apply, single_ofLp_apply]
      have hrow : ∀ r : Fin 3,
          ∑ c : Fin 3, ρ.M.mat r c * (if c = i then (1 : ℂ) else 0) = ρ.M.mat r i :=
        fun r => by simp
      simp_rw [hrow]
      simp
    rw [h2] at h1
    linarith
  have hsum : ρ.M.trace = (ρ.M.mat 0 0).re + (ρ.M.mat 1 1).re + (ρ.M.mat 2 2).re := by
    simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [ρ.tr, hval 0, hval 1, hval 2] at hsum
  norm_num at hsum

end DimTwoSharpnessAndQutritWitness

assert_no_sorry gleason_real3
assert_no_sorry gleason_frame_function
assert_no_sorry gleason_born_rule
assert_no_sorry gleason_born_rule_dim_ge_three
assert_no_sorry gleason_bijection
assert_no_sorry gleason_fails_dim_two
assert_no_sorry qutrit_gleason_positive_witness
assert_no_sorry nonadditive_proj_breaks_gleason

assert_pure_kernel gleason_real3
assert_pure_kernel gleason_frame_function
assert_pure_kernel gleason_born_rule
assert_pure_kernel gleason_born_rule_dim_ge_three
assert_pure_kernel gleason_bijection
assert_pure_kernel gleason_fails_dim_two
assert_pure_kernel qutrit_gleason_positive_witness
assert_pure_kernel nonadditive_proj_breaks_gleason

assert_statement_coupled gleason_real3 [RealFrameFunction]
assert_statement_coupled gleason_frame_function [ComplexFrameFunction, MState]
assert_statement_coupled gleason_born_rule [Projector, ProjectionMeasure, MState]
assert_statement_coupled gleason_born_rule_dim_ge_three [Projector, ProjectionMeasure, MState]
assert_statement_coupled gleason_bijection [bornProjectionMeasure, ProjectionMeasure, MState]
assert_statement_coupled gleason_fails_dim_two [cubicFrameDimTwo, cubicProjMeasureDimTwo, Projector, MState]
assert_statement_coupled qutrit_gleason_positive_witness [Projector, ProjectionMeasure, MState, qutritPlusProjector]
assert_statement_coupled nonadditive_proj_breaks_gleason [Projector, MState, squaredProjFunctional]

end PhysProof.ItFromBit
