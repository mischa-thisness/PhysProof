import PhysProof.Algebra.LieGroup.EuclideanSpinActionKernel

/-! Actual Spin embeddings induced by Euclidean quadratic isometries — The genuine Clifford algebra map sends even unit words to even unit words. -/

noncomputable section

namespace PhysProof.EuclideanSpin

open CliffordAlgebra SpecialOrthogonalReflections
open WithLp (ofLp toLp)

theorem quadraticIsometry_injective {m n : ℕ}
    (f : quadraticForm m →qᵢ quadraticForm n) : Function.Injective f := by
  intro v w h
  have hq : quadraticForm m (v - w) = 0 := by
    rw [← f.map_app, map_sub, h, sub_self, map_zero]
  have hn := quadraticForm_euclidean (toLp 2 (v - w) : Vec m)
  change quadraticForm m (v - w) = ‖(toLp 2 (v - w) : Vec m)‖ ^ 2 at hn
  have hz : (toLp 2 (v - w) : Vec m) = 0 := norm_eq_zero.mp (by nlinarith)
  exact sub_eq_zero.mp (congrArg ofLp hz)

theorem cliffordMap_star {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (x : Clifford m) : CliffordAlgebra.map f (star x) = star (CliffordAlgebra.map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [star_algebraMap, AlgHom.commutes]
  | ι v => simp only [star_ι, map_neg, map_apply_ι]
  | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

theorem cliffordMap_vectorWord {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (l : List (Fin m → ℝ)) :
    CliffordAlgebra.map f (vectorWord l) = vectorWord (l.map f) := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [vectorWord_cons, map_mul, map_apply_ι, ih, List.map_cons]

theorem cliffordMap_mem_spin {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (g : Spin m) : CliffordAlgebra.map f g.val ∈ spinGroup (quadraticForm n) := by
  obtain ⟨l, hl, he, hg⟩ := spin_even_unit_word g
  rw [hg, cliffordMap_vectorWord]
  apply vectorWord_mem_spin
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [f.map_app]
    exact hl w hw
  · simpa only [List.length_map] using he

noncomputable def mapSpin {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n) :
    Spin m →* Spin n where
  toFun g := ⟨CliffordAlgebra.map f g.val, cliffordMap_mem_spin f g⟩
  map_one' := Subtype.ext (map_one (CliffordAlgebra.map f))
  map_mul' g h := Subtype.ext (map_mul (CliffordAlgebra.map f) g.val h.val)

@[simp] theorem mapSpin_val {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (g : Spin m) : (mapSpin f g).val = CliffordAlgebra.map f g.val := rfl

theorem continuous_mapSpin {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n) :
    Continuous (mapSpin f) :=
  ((IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.map f).toLinearMap).comp
    continuous_subtype_val).subtype_mk _

theorem mapSpin_vectorAction {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (g : Spin m) (v : Fin m → ℝ) :
    vectorAction n (mapSpin f g) (f v) = f (vectorAction m g v) := by
  apply iota_injective n
  have h := congrArg (CliffordAlgebra.map f) (vectorAction_spec g v)
  simp only [map_apply_ι, map_mul, cliffordMap_star] at h
  simpa only [vectorAction_spec, mapSpin_val] using h.symm

theorem mapSpin_injective {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n) :
    Function.Injective (mapSpin f) := by
  apply (injective_iff_map_eq_one (mapSpin f)).mpr
  intro g hg
  have ha : vectorAction m g = 1 := by
    apply LinearEquiv.ext
    intro v
    apply quadraticIsometry_injective f
    have he := mapSpin_vectorAction f g v
    rw [hg, map_one] at he
    exact he.symm
  rcases (vectorAction_kernel_iff g).mp ha with h | h
  · exact Subtype.ext h
  · have he := congrArg Subtype.val hg
    have hn : (-1 : Clifford n) = 1 := by
      simpa only [mapSpin_val, h, map_neg, map_one, Submonoid.coe_one] using he
    have hr : (-1 : ℝ) = 1 := (algebraMap ℝ (Clifford n)).injective (by
      simpa only [map_neg, map_one] using hn)
    norm_num at hr

theorem mapSpin_pair {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (v w : Fin m → ℝ) (hv : quadraticForm m v = 1) (hw : quadraticForm m w = 1) :
    mapSpin f (pair v w hv hw) =
      pair (f v) (f w) ((f.map_app v).trans hv) ((f.map_app w).trans hw) := by
  apply Subtype.ext
  change CliffordAlgebra.map f (ι (quadraticForm m) v * ι (quadraticForm m) w) = _
  simp only [map_mul, map_apply_ι]
  rfl

theorem mapSpin_minusOne {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (i : Fin m) (j : Fin n) : mapSpin f (minusOne i) = minusOne j := by
  apply Subtype.ext
  change CliffordAlgebra.map f (-1) = -1
  simp

def leftQuadraticEmbedding (m n : ℕ) : quadraticForm m →qᵢ quadraticForm (m + n) where
  toFun v := Fin.append v 0
  map_add' v w := by
    ext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_smul' r v := by
    ext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_app' v := by simp [quadraticForm_apply, Fin.sum_univ_add]

def rightQuadraticEmbedding (m n : ℕ) : quadraticForm n →qᵢ quadraticForm (m + n) where
  toFun v := Fin.append 0 v
  map_add' v w := by
    ext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_smul' r v := by
    ext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_app' v := by simp [quadraticForm_apply, Fin.sum_univ_add]

def leftSpinEmbedding (m n : ℕ) : Spin m →* Spin (m + n) := mapSpin (leftQuadraticEmbedding m n)

def rightSpinEmbedding (m n : ℕ) : Spin n →* Spin (m + n) := mapSpin (rightQuadraticEmbedding m n)

theorem leftSpinEmbedding_injective (m n : ℕ) : Function.Injective (leftSpinEmbedding m n) :=
  mapSpin_injective _

theorem rightSpinEmbedding_injective (m n : ℕ) : Function.Injective (rightSpinEmbedding m n) :=
  mapSpin_injective _

theorem continuous_leftSpinEmbedding (m n : ℕ) : Continuous (leftSpinEmbedding m n) :=
  continuous_mapSpin _

theorem continuous_rightSpinEmbedding (m n : ℕ) : Continuous (rightSpinEmbedding m n) :=
  continuous_mapSpin _

theorem leftSpinEmbedding_vectorAction (m n : ℕ) (g : Spin m) (v : Fin m → ℝ) :
    vectorAction (m + n) (leftSpinEmbedding m n g) (Fin.append v 0) =
      Fin.append (vectorAction m g v) 0 := mapSpin_vectorAction _ _ _

theorem rightSpinEmbedding_vectorAction (m n : ℕ) (g : Spin n) (v : Fin n → ℝ) :
    vectorAction (m + n) (rightSpinEmbedding m n g) (Fin.append 0 v) =
      Fin.append 0 (vectorAction n g v) := mapSpin_vectorAction _ _ _

theorem mapSpin_zero_control {n : ℕ} (f : quadraticForm 0 →qᵢ quadraticForm n)
    (g : Spin 0) : g = 1 ∧ mapSpin f g = 1 := by
  exact ⟨spin_zero_eq_one g, by rw [spin_zero_eq_one g, map_one]⟩

theorem gut_block_minusOne_control :
    leftSpinEmbedding 6 4 (minusOne (0 : Fin 6)) = minusOne (0 : Fin 10) ∧
      rightSpinEmbedding 6 4 (minusOne (0 : Fin 4)) = minusOne (0 : Fin 10) ∧
      minusOne (0 : Fin 10) ≠ 1 :=
  ⟨mapSpin_minusOne _ _ _, mapSpin_minusOne _ _ _, minusOne_ne_one _⟩

theorem gut_left_halfTurn_action :
    vectorAction 10 (leftSpinEmbedding 6 4
      (pair (axis (0 : Fin 6)) (axis 1) (quadraticForm_axis 0) (quadraticForm_axis 1)))
      (Fin.append (axis (0 : Fin 6)) (0 : Fin 4 → ℝ)) =
        Fin.append (-axis (0 : Fin 6)) (0 : Fin 4 → ℝ) := by
  rw [leftSpinEmbedding_vectorAction 6 4, vectorAction_pair_axis_left _ _ (by decide)]

theorem gut_right_halfTurn_action :
    vectorAction 10 (rightSpinEmbedding 6 4
      (pair (axis (0 : Fin 4)) (axis 1) (quadraticForm_axis 0) (quadraticForm_axis 1)))
      (Fin.append (0 : Fin 6 → ℝ) (axis (0 : Fin 4))) =
        Fin.append (0 : Fin 6 → ℝ) (-axis (0 : Fin 4)) := by
  rw [rightSpinEmbedding_vectorAction 6 4, vectorAction_pair_axis_left _ _ (by decide)]

theorem mapSpin_axis_pair_ne_one {m n : ℕ} (f : quadraticForm m →qᵢ quadraticForm n)
    (i j : Fin m) (hij : i ≠ j) :
    mapSpin f (pair (axis i) (axis j) (quadraticForm_axis i) (quadraticForm_axis j)) ≠ 1 := by
  intro h
  have he := (mapSpin_injective f) (h.trans (map_one (mapSpin f)).symm)
  have ha := vectorAction_pair_axis_left i j hij
  rw [he, map_one] at ha
  have hc := congrFun ha i
  norm_num [axis] at hc

theorem gut_halfTurns_ne_one :
    leftSpinEmbedding 6 4
      (pair (axis (0 : Fin 6)) (axis 1) (quadraticForm_axis 0) (quadraticForm_axis 1)) ≠ 1 ∧
    rightSpinEmbedding 6 4
      (pair (axis (0 : Fin 4)) (axis 1) (quadraticForm_axis 0) (quadraticForm_axis 1)) ≠ 1 :=
  ⟨mapSpin_axis_pair_ne_one _ _ _ (by decide), mapSpin_axis_pair_ne_one _ _ _ (by decide)⟩

assert_pure_kernel quadraticIsometry_injective
assert_pure_kernel cliffordMap_star
assert_pure_kernel cliffordMap_vectorWord
assert_pure_kernel cliffordMap_mem_spin
assert_pure_kernel mapSpin
assert_pure_kernel mapSpin_val
assert_pure_kernel continuous_mapSpin
assert_pure_kernel mapSpin_vectorAction
assert_pure_kernel mapSpin_injective
assert_pure_kernel mapSpin_pair
assert_pure_kernel mapSpin_minusOne
assert_pure_kernel leftSpinEmbedding_injective
assert_pure_kernel rightSpinEmbedding_injective
assert_pure_kernel continuous_leftSpinEmbedding
assert_pure_kernel continuous_rightSpinEmbedding
assert_pure_kernel leftSpinEmbedding_vectorAction
assert_pure_kernel rightSpinEmbedding_vectorAction
assert_pure_kernel mapSpin_zero_control
assert_pure_kernel gut_block_minusOne_control
assert_pure_kernel gut_left_halfTurn_action
assert_pure_kernel gut_right_halfTurn_action

assert_pure_kernel mapSpin_axis_pair_ne_one
assert_pure_kernel gut_halfTurns_ne_one

end PhysProof.EuclideanSpin
