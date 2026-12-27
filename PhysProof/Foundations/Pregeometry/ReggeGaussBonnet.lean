import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! Regge Gauss–Bonnet — Triangle complexes, no boundary (each edge in exactly two triangles): total angle deficit is 2πχ for all edge lengths. Regular caps on a round sphere: deficit per circumcentric area tends to 1/R². 2D only. -/

open Filter Topology Finset

namespace PhysProof.Pregeometry.ReggeSurface

noncomputable def angleOpp (a b c : ℝ) : ℝ :=
  Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))

noncomputable def fourArea (a b c : ℝ) : ℝ :=
  Real.sqrt ((a + b + c) * (b + c - a) * (c + a - b) * (a + b - c))

theorem side_pos {a b c : ℝ} (h2 : b < c + a) (h3 : c < a + b) : 0 < a := by
  linarith

theorem fourArea_pos {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    0 < fourArea a b c := by
  have ha := side_pos h2 h3
  have hb := side_pos h3 h1
  have hc := side_pos h1 h2
  refine Real.sqrt_pos.2 ?_
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem fourArea_rotate (a b c : ℝ) : fourArea b c a = fourArea a b c := by
  unfold fourArea
  congr 1
  ring

theorem fourArea_sq {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    fourArea a b c ^ 2 = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
  have ha := side_pos h2 h3
  have hb := side_pos h3 h1
  have hc := side_pos h1 h2
  have hnn : 0 ≤ (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) :=
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)).le
  unfold fourArea
  rw [Real.sq_sqrt hnn]
  ring

theorem cos_angleOpp {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    Real.cos (angleOpp a b c) * (2 * b * c) = b ^ 2 + c ^ 2 - a ^ 2 := by
  have ha := side_pos h2 h3
  have hb := side_pos h3 h1
  have hc := side_pos h1 h2
  have hbc : 0 < 2 * b * c := by positivity
  have hlow : -1 ≤ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    rw [le_div_iff₀ hbc]
    nlinarith [mul_pos (sub_pos.2 h1) (add_pos (add_pos ha hb) hc)]
  have hupp : (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ≤ 1 := by
    rw [div_le_iff₀ hbc]
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
  unfold angleOpp
  rw [Real.cos_arccos hlow hupp, div_mul_cancel₀ _ hbc.ne']

theorem angleOpp_nonneg (a b c : ℝ) : 0 ≤ angleOpp a b c := Real.arccos_nonneg _

theorem angleOpp_le_pi (a b c : ℝ) : angleOpp a b c ≤ Real.pi := Real.arccos_le_pi _

theorem sin_angleOpp {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    Real.sin (angleOpp a b c) * (2 * b * c) = fourArea a b c := by
  have hb := side_pos h3 h1
  have hc := side_pos h1 h2
  have hsin : 0 ≤ Real.sin (angleOpp a b c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angleOpp_nonneg a b c) (angleOpp_le_pi a b c)
  have hcos := cos_angleOpp h1 h2 h3
  refine (sq_eq_sq₀ (mul_nonneg hsin (by positivity)) (fourArea_pos h1 h2 h3).le).1 ?_
  rw [fourArea_sq h1 h2 h3, ← hcos]
  linear_combination (4 * b ^ 2 * c ^ 2) * Real.sin_sq_add_cos_sq (angleOpp a b c)

theorem angle_sum {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    angleOpp a b c + angleOpp b c a + angleOpp c a b = Real.pi := by
  have ha := side_pos h2 h3
  have hb := side_pos h3 h1
  have hc := side_pos h1 h2
  have cA := cos_angleOpp h1 h2 h3
  have cB := cos_angleOpp h2 h3 h1
  have cC := cos_angleOpp h3 h1 h2
  have sA := sin_angleOpp h1 h2 h3
  have sB := sin_angleOpp h2 h3 h1
  rw [fourArea_rotate] at sB
  have hF := fourArea_pos h1 h2 h3
  have hF2 := fourArea_sq h1 h2 h3
  have hA0 := angleOpp_nonneg a b c
  have hB0 := angleOpp_nonneg b c a
  have hC0 := angleOpp_nonneg c a b
  have hA1 := angleOpp_le_pi a b c
  have hB1 := angleOpp_le_pi b c a
  have hC1 := angleOpp_le_pi c a b
  generalize angleOpp a b c = A at *
  generalize angleOpp b c a = B at *
  generalize angleOpp c a b = C at *
  generalize fourArea a b c = F at *
  have hden : 0 < 4 * a * b * c ^ 2 := by positivity
  have hsin : 0 < Real.sin (A + B) := by
    have e : Real.sin (A + B) * (4 * a * b * c ^ 2) = 2 * c ^ 2 * F := by
      rw [Real.sin_add]
      calc (Real.sin A * Real.cos B + Real.cos A * Real.sin B) * (4 * a * b * c ^ 2)
          = (Real.sin A * (2 * b * c)) * (Real.cos B * (2 * c * a))
            + (Real.cos A * (2 * b * c)) * (Real.sin B * (2 * c * a)) := by ring
        _ = 2 * c ^ 2 * F := by rw [cA, cB, sA, sB]; ring
    have hpos : 0 < Real.sin (A + B) * (4 * a * b * c ^ 2) := by
      rw [e]; positivity
    exact pos_of_mul_pos_left hpos hden.le
  have hAB : A + B ≤ Real.pi := by
    by_contra hcon
    push Not at hcon
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := A + B - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have hcos : Real.cos (A + B) = Real.cos (Real.pi - C) := by
    rw [Real.cos_pi_sub, Real.cos_add]
    refine mul_right_cancel₀ hden.ne' ?_
    calc (Real.cos A * Real.cos B - Real.sin A * Real.sin B) * (4 * a * b * c ^ 2)
        = (Real.cos A * (2 * b * c)) * (Real.cos B * (2 * c * a))
          - (Real.sin A * (2 * b * c)) * (Real.sin B * (2 * c * a)) := by ring
      _ = -(a ^ 2 + b ^ 2 - c ^ 2) * (2 * c ^ 2) := by
          rw [cA, cB, sA, sB]
          linear_combination (-1 : ℝ) * hF2
      _ = -Real.cos C * (4 * a * b * c ^ 2) := by
          rw [← cC]; ring
  have := Real.injOn_cos ⟨add_nonneg hA0 hB0, hAB⟩
    ⟨by linarith, by linarith⟩ hcos
  linarith

theorem angleOpp_equilateral : angleOpp 1 1 1 = Real.pi / 3 := by
  have h := angle_sum (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  linarith

section Triangulation

variable {V : Type*} [DecidableEq V]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ClosedTriangulation (V : Type*) [DecidableEq V] where
  triangles : Finset (Finset V)
  card_triangle : ∀ t ∈ triangles, #t = 3
  two_triangles : ∀ t ∈ triangles, ∀ e ∈ t.powersetCard 2, #{s ∈ triangles | e ⊆ s} = 2

def ClosedTriangulation.vertices (K : ClosedTriangulation V) : Finset V :=
  K.triangles.biUnion id

def ClosedTriangulation.edges (K : ClosedTriangulation V) : Finset (Finset V) :=
  K.triangles.biUnion (powersetCard 2)

def ClosedTriangulation.eulerChar (K : ClosedTriangulation V) : ℤ :=
  (#K.vertices : ℤ) - #K.edges + #K.triangles

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure EdgeLengths (K : ClosedTriangulation V) where
  len : V → V → ℝ
  symm : ∀ x y, len x y = len y x
  strict : ∀ a b c, {a, b, c} ∈ K.triangles → len b c < len c a + len a b

noncomputable def cornerAngle (len : V → V → ℝ) (t : Finset V) (v : V) : ℝ :=
  Real.arccos ((∑ x ∈ t.erase v, len v x ^ 2
    - (∑ p ∈ (t.erase v).offDiag, len p.1 p.2 ^ 2) / 2) / (2 * ∏ x ∈ t.erase v, len v x))

theorem cornerAngle_eq {len : V → V → ℝ} (hs : ∀ x y, len x y = len y x) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cornerAngle len {a, b, c} a = angleOpp (len b c) (len c a) (len a b) := by
  have he : ({a, b, c} : Finset V).erase a = {b, c} :=
    erase_insert (by simp [hab, hac])
  have ho : ({b, c} : Finset V).offDiag = {(b, c), (c, b)} := by
    ext ⟨x, y⟩
    simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, h⟩
      · exact absurd rfl h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, hbc⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, hbc.symm⟩
  have hne : (b, c) ≠ (c, b) := fun h => hbc (Prod.mk.inj h).1
  unfold cornerAngle angleOpp
  rw [he, ho]
  simp only [sum_pair hbc, sum_pair hne, prod_pair hbc, hs c b, hs a c]
  congr 1
  ring

theorem cornerAngle_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : V → E) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cornerAngle (fun x y => dist (p x) (p y)) {a, b, c} a =
      InnerProductGeometry.angle (p b - p a) (p c - p a) := by
  rw [cornerAngle_eq (fun x y => dist_comm (p x) (p y)) hab hac hbc]
  change angleOpp (dist (p b) (p c)) (dist (p c) (p a)) (dist (p a) (p b)) = _
  unfold angleOpp InnerProductGeometry.angle
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, dist_comm (p a) (p b), dist_eq_norm, dist_eq_norm, dist_eq_norm]
  congr 1
  ring

theorem corner_split {t : Finset V} (ht : #t = 3) {v : V} (hv : v ∈ t) :
    ∃ b c, v ≠ b ∧ v ≠ c ∧ b ≠ c ∧ t = {v, b, c} := by
  have h2 : #(t.erase v) = 2 := by
    rw [card_erase_of_mem hv, ht]
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.1 h2
  have hb : b ∈ t.erase v := by rw [he]; simp
  have hc : c ∈ t.erase v := by rw [he]; simp
  exact ⟨b, c, (ne_of_mem_erase hb).symm, (ne_of_mem_erase hc).symm, hbc,
    by rw [← he, insert_erase hv]⟩

theorem triangle_angle_sum {K : ClosedTriangulation V} (l : EdgeLengths K) {t : Finset V}
    (ht : t ∈ K.triangles) : ∑ v ∈ t, cornerAngle l.len t v = Real.pi := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (K.card_triangle t ht)
  have r1 : ({a, b, c} : Finset V) = {b, c, a} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  have r2 : ({a, b, c} : Finset V) = {c, a, b} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  have eA := cornerAngle_eq l.symm hab hac hbc
  have eB : cornerAngle l.len {a, b, c} b = angleOpp (l.len c a) (l.len a b) (l.len b c) := by
    rw [r1]; exact cornerAngle_eq l.symm hbc hab.symm hac.symm
  have eC : cornerAngle l.len {a, b, c} c = angleOpp (l.len a b) (l.len b c) (l.len c a) := by
    rw [r2]; exact cornerAngle_eq l.symm hac.symm hbc.symm hab
  have h1 := l.strict a b c ht
  have h2 := l.strict b c a (by rwa [← r1])
  have h3 := l.strict c a b (by rwa [← r2])
  have hs := angle_sum h1 h2 h3
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, eA, eB, eC]
  linarith

theorem three_mul_card_triangles (K : ClosedTriangulation V) :
    3 * #K.triangles = 2 * #K.edges := by
  have hl : ∑ t ∈ K.triangles, ∑ _e ∈ t.powersetCard 2, 1 = #K.triangles * 3 := by
    refine sum_const_nat fun t ht => ?_
    have h32 : Nat.choose 3 2 = 3 := by decide
    rw [← card_eq_sum_ones, card_powersetCard, K.card_triangle t ht, h32]
  have hr : ∑ e ∈ K.edges, ∑ t ∈ K.triangles with e ⊆ t, 1 = #K.edges * 2 := by
    refine sum_const_nat fun e he => ?_
    obtain ⟨t, ht, het⟩ := mem_biUnion.1 he
    rw [← card_eq_sum_ones]
    exact K.two_triangles t ht e het
  have hsw : ∑ t ∈ K.triangles, ∑ _e ∈ t.powersetCard 2, 1
      = ∑ e ∈ K.edges, ∑ t ∈ K.triangles with e ⊆ t, 1 := by
    refine sum_comm' fun t e => ?_
    constructor
    · rintro ⟨ht, he⟩
      exact ⟨mem_filter.2 ⟨ht, (mem_powersetCard.1 he).1⟩, mem_biUnion.2 ⟨t, ht, he⟩⟩
    · rintro ⟨hte, he⟩
      obtain ⟨ht, hsub⟩ := mem_filter.1 hte
      obtain ⟨s, _, hs⟩ := mem_biUnion.1 he
      exact ⟨ht, mem_powersetCard.2 ⟨hsub, (mem_powersetCard.1 hs).2⟩⟩
  rw [hl, hr] at hsw
  omega

noncomputable def deficit {K : ClosedTriangulation V} (l : EdgeLengths K) (v : V) : ℝ :=
  2 * Real.pi - ∑ t ∈ K.triangles with v ∈ t, cornerAngle l.len t v

noncomputable def totalDeficit {K : ClosedTriangulation V} (l : EdgeLengths K) : ℝ :=
  ∑ v ∈ K.vertices, deficit l v

theorem regge_gauss_bonnet {K : ClosedTriangulation V} (l : EdgeLengths K) :
    totalDeficit l = 2 * Real.pi * K.eulerChar := by
  have hsw : ∑ v ∈ K.vertices, ∑ t ∈ K.triangles with v ∈ t, cornerAngle l.len t v
      = ∑ t ∈ K.triangles, ∑ v ∈ t, cornerAngle l.len t v := by
    refine sum_comm' fun v t => ?_
    constructor
    · rintro ⟨_, ht⟩
      obtain ⟨ht, hv⟩ := mem_filter.1 ht
      exact ⟨hv, ht⟩
    · rintro ⟨hv, ht⟩
      exact ⟨mem_biUnion.2 ⟨t, ht, hv⟩, mem_filter.2 ⟨ht, hv⟩⟩
  have hang : ∑ t ∈ K.triangles, ∑ v ∈ t, cornerAngle l.len t v = #K.triangles * Real.pi := by
    have e : ∀ t ∈ K.triangles, ∑ v ∈ t, cornerAngle l.len t v = Real.pi :=
      fun t ht => triangle_angle_sum l ht
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  have hcount : (3 : ℝ) * #K.triangles = 2 * #K.edges := by
    exact_mod_cast three_mul_card_triangles K
  unfold totalDeficit deficit ClosedTriangulation.eulerChar
  rw [sum_sub_distrib, hsw, hang, sum_const, nsmul_eq_mul]
  push_cast
  linear_combination (-Real.pi) * hcount

theorem totalDeficit_independent {K : ClosedTriangulation V} (l l' : EdgeLengths K) :
    totalDeficit l = totalDeficit l' := by
  rw [regge_gauss_bonnet, regge_gauss_bonnet]

theorem tendsto_totalDeficit {W : ℕ → Type*} [∀ n, DecidableEq (W n)]
    {K : ∀ n, ClosedTriangulation (W n)} (l : ∀ n, EdgeLengths (K n)) (χ : ℤ)
    (hχ : ∀ᶠ n in atTop, (K n).eulerChar = χ) :
    Tendsto (fun n => totalDeficit (l n)) atTop (𝓝 (2 * Real.pi * χ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hχ] with n hn
  rw [regge_gauss_bonnet, hn]

noncomputable def unitLengths (K : ClosedTriangulation V) : EdgeLengths K where
  len _ _ := 1
  symm _ _ := rfl
  strict _ _ _ _ := by norm_num

theorem deficit_unit (K : ClosedTriangulation V) (v : V) :
    deficit (unitLengths K) v
      = 2 * Real.pi - #{t ∈ K.triangles | v ∈ t} * (Real.pi / 3) := by
  have h : ∀ t ∈ K.triangles.filter (v ∈ ·),
      cornerAngle (unitLengths K).len t v = Real.pi / 3 := by
    intro t ht
    obtain ⟨htK, hv⟩ := mem_filter.1 ht
    obtain ⟨b, c, hb, hc, hbc, rfl⟩ := corner_split (K.card_triangle t htK) hv
    rw [cornerAngle_eq (unitLengths K).symm hb hc hbc]
    exact angleOpp_equilateral
  unfold deficit
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

end Triangulation

def tetrahedron : ClosedTriangulation (Fin 4) where
  triangles := powersetCard 3 univ
  card_triangle := by decide +kernel
  two_triangles := by decide +kernel

theorem tetrahedron_eulerChar : tetrahedron.eulerChar = 2 := by decide +kernel

theorem tetrahedron_deficit (v : Fin 4) : deficit (unitLengths tetrahedron) v = Real.pi := by
  have h : ∀ v : Fin 4, #{t ∈ tetrahedron.triangles | v ∈ t} = 3 := by decide +kernel
  rw [deficit_unit, h v]
  push_cast
  ring

theorem tetrahedron_total (l : EdgeLengths tetrahedron) : totalDeficit l = 4 * Real.pi := by
  rw [regge_gauss_bonnet, tetrahedron_eulerChar]
  push_cast
  ring

def sevenVertexTorus : ClosedTriangulation (Fin 7) where
  triangles := univ.image (fun i => {i, i + 1, i + 3}) ∪ univ.image (fun i => {i, i + 2, i + 3})
  card_triangle := by decide +kernel
  two_triangles := by decide +kernel

theorem sevenVertexTorus_eulerChar : sevenVertexTorus.eulerChar = 0 := by decide +kernel

theorem sevenVertexTorus_deficit (v : Fin 7) :
    deficit (unitLengths sevenVertexTorus) v = 0 := by
  have h : ∀ v : Fin 7, #{t ∈ sevenVertexTorus.triangles | v ∈ t} = 6 := by decide +kernel
  rw [deficit_unit, h v]
  push_cast
  ring

theorem sevenVertexTorus_total (l : EdgeLengths sevenVertexTorus) : totalDeficit l = 0 := by
  rw [regge_gauss_bonnet, sevenVertexTorus_eulerChar]
  simp

section Sphere

noncomputable def voronoiCorner (a b c : ℝ) : ℝ :=
  (b ^ 2 * Real.cot (angleOpp b c a) + c ^ 2 * Real.cot (angleOpp c a b)) / 8

theorem cot_angleOpp {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    Real.cot (angleOpp a b c) * fourArea a b c = b ^ 2 + c ^ 2 - a ^ 2 := by
  have hF := fourArea_pos h1 h2 h3
  have hs := sin_angleOpp h1 h2 h3
  have hc := cos_angleOpp h1 h2 h3
  have hs0 : Real.sin (angleOpp a b c) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact hF.ne hs
  rw [Real.cot_eq_cos_div_sin, ← hs, ← hc]
  field_simp

theorem voronoiCorner_mul {a b c : ℝ} (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    voronoiCorner a b c * (8 * fourArea a b c)
      = b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) + c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by
  have hB := cot_angleOpp h2 h3 h1
  have hC := cot_angleOpp h3 h1 h2
  rw [fourArea_rotate] at hB
  rw [← fourArea_rotate c a b] at hC
  unfold voronoiCorner
  linear_combination b ^ 2 * hB + c ^ 2 * hC

noncomputable def spherePoint (R h φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R * (Real.sin h * Real.cos φ), R * (Real.sin h * Real.sin φ), R * Real.cos h]

theorem dist_sq_spherePoint (R h φ h' φ' : ℝ) :
    dist (spherePoint R h φ) (spherePoint R h' φ') ^ 2
      = 2 * R ^ 2 * (1 - (Real.sin h * Real.sin h' * Real.cos (φ - φ')
        + Real.cos h * Real.cos h')) := by
  have e0 : spherePoint R h φ 0 = R * (Real.sin h * Real.cos φ) := rfl
  have e1 : spherePoint R h φ 1 = R * (Real.sin h * Real.sin φ) := rfl
  have e2 : spherePoint R h φ 2 = R * Real.cos h := rfl
  have f0 : spherePoint R h' φ' 0 = R * (Real.sin h' * Real.cos φ') := rfl
  have f1 : spherePoint R h' φ' 1 = R * (Real.sin h' * Real.sin φ') := rfl
  have f2 : spherePoint R h' φ' 2 = R * Real.cos h' := rfl
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, e0, e1, e2, f0, f1, f2,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs, Real.cos_sub]
  linear_combination R ^ 2 * Real.sin h ^ 2 * Real.sin_sq_add_cos_sq φ
    + R ^ 2 * Real.sin h' ^ 2 * Real.sin_sq_add_cos_sq φ'
    + R ^ 2 * Real.sin_sq_add_cos_sq h + R ^ 2 * Real.sin_sq_add_cos_sq h'

theorem norm_spherePoint {R : ℝ} (hR : 0 < R) (h φ : ℝ) : ‖spherePoint R h φ‖ = R := by
  refine (sq_eq_sq₀ (norm_nonneg _) hR.le).1 ?_
  have e0 : spherePoint R h φ 0 = R * (Real.sin h * Real.cos φ) := rfl
  have e1 : spherePoint R h φ 1 = R * (Real.sin h * Real.sin φ) := rfl
  have e2 : spherePoint R h φ 2 = R * Real.cos h := rfl
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, e0, e1, e2]
  linear_combination R ^ 2 * Real.sin h ^ 2 * Real.sin_sq_add_cos_sq φ
    + R ^ 2 * Real.sin_sq_add_cos_sq h

noncomputable def pole (R : ℝ) : EuclideanSpace ℝ (Fin 3) := spherePoint R 0 0

noncomputable def rim (n : ℕ) (R h : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  spherePoint R h (2 * Real.pi * k / n)

noncomputable def capDeficit (n : ℕ) (R h : ℝ) : ℝ :=
  2 * Real.pi - ∑ k ∈ range n, angleOpp (dist (rim n R h k) (rim n R h (k + 1)))
    (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1)))

noncomputable def capVoronoiArea (n : ℕ) (R h : ℝ) : ℝ :=
  ∑ k ∈ range n, voronoiCorner (dist (rim n R h k) (rim n R h (k + 1)))
    (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1)))

noncomputable def capArea (n : ℕ) (R h : ℝ) : ℝ :=
  ∑ k ∈ range n, fourArea (dist (rim n R h k) (rim n R h (k + 1)))
    (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1))) / 4

noncomputable def voronoiCurvature (n : ℕ) (R h : ℝ) : ℝ :=
  capDeficit n R h / capVoronoiArea n R h

noncomputable def barycentricCurvature (n : ℕ) (R h : ℝ) : ℝ :=
  capDeficit n R h / (capArea n R h / 3)

noncomputable def shape (c u : ℝ) : ℝ :=
  Real.sqrt ((2 - u) * (1 - c) * (4 - (2 - u) * (1 - c)))

theorem shape_pos {c u : ℝ} (hc1 : -1 < c) (hc2 : c < 1) (hu0 : 0 ≤ u) (hu2 : u < 2) :
    0 < shape c u := by
  refine Real.sqrt_pos.2 (mul_pos (mul_pos (by linarith) (by linarith)) ?_)
  nlinarith [mul_nonneg hu0 (sub_pos.2 hc2).le]

theorem isosceles_corner {R c u a b : ℝ} (hR : 0 < R) (hc1 : -1 < c) (hc2 : c < 1)
    (hu0 : 0 < u) (hu2 : u < 2) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ^ 2 = 2 * R ^ 2 * (u * (2 - u) * (1 - c))) (hb : b ^ 2 = 2 * R ^ 2 * u) :
    angleOpp a b b = Real.arccos (c + (1 - c) / 2 * u)
      ∧ voronoiCorner a b b * (2 * shape c u) = R ^ 2 * u * ((2 - u) * (1 - c))
      ∧ fourArea a b b = 2 * R ^ 2 * u * shape c u := by
  have h2u : 0 < 2 - u := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hapos : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h => ?_
    have : 0 < a ^ 2 := by rw [ha]; positivity
    rw [← h] at this
    norm_num at this
  have hbpos : 0 < b := by
    refine lt_of_le_of_ne hb0 fun h => ?_
    have : 0 < b ^ 2 := by rw [hb]; positivity
    rw [← h] at this
    norm_num at this
  have hw : (2 - u) * (1 - c) < 4 := by nlinarith [mul_pos hu0 h1c]
  have hab : a < b + b := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have hK : 0 < 2 * R ^ 2 * u := by positivity
    calc a ^ 2 = (2 * R ^ 2 * u) * ((2 - u) * (1 - c)) := by rw [ha]; ring
      _ < (2 * R ^ 2 * u) * 4 := mul_lt_mul_of_pos_left hw hK
      _ = (b + b) ^ 2 := by rw [← hb]; ring
  have hS := shape_pos hc1 hc2 hu0.le hu2
  have hF : fourArea a b b = 2 * R ^ 2 * u * shape c u := by
    unfold fourArea shape
    rw [show (a + b + b) * (b + b - a) * (b + a - b) * (a + b - b)
        = (2 * R ^ 2 * u) ^ 2 * ((2 - u) * (1 - c) * (4 - (2 - u) * (1 - c))) by
      linear_combination
        (4 * b ^ 2 - a ^ 2 - 2 * R ^ 2 * (u * (2 - u) * (1 - c))) * ha
          + 4 * (2 * R ^ 2 * (u * (2 - u) * (1 - c))) * hb,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_, hF⟩
  · unfold angleOpp
    congr 1
    rw [div_eq_iff (by positivity)]
    linear_combination (1 - c) * (2 - u) * hb - ha
  · have hv := voronoiCorner_mul hab (by linarith) (by linarith)
    rw [hF] at hv
    have hK : 8 * R ^ 2 * u ≠ 0 := by positivity
    refine mul_left_cancel₀ hK ?_
    calc 8 * R ^ 2 * u * (voronoiCorner a b b * (2 * shape c u))
        = voronoiCorner a b b * (8 * (2 * R ^ 2 * u * shape c u)) := by ring
      _ = 2 * (a ^ 2 * b ^ 2) := by rw [hv]; ring
      _ = 8 * R ^ 2 * u * (R ^ 2 * u * ((2 - u) * (1 - c))) := by rw [ha, hb]; ring

theorem rim_angle_mem {n : ℕ} (hn : 3 ≤ n) :
    0 < 2 * Real.pi / n ∧ 2 * Real.pi / n < Real.pi := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn0]
  nlinarith

theorem cos_strict {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi) :
    -1 < Real.cos x ∧ Real.cos x < 1 := by
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    rwa [Real.cos_pi] at this
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    rwa [Real.cos_zero] at this

theorem cap_formulas {n : ℕ} (hn : 3 ≤ n) {R h : ℝ} (hR : 0 < R) (h0 : 0 < h)
    (h1 : h < Real.pi) :
    capDeficit n R h = n * (2 * Real.pi / n - Real.arccos (Real.cos (2 * Real.pi / n)
        + (1 - Real.cos (2 * Real.pi / n)) / 2 * (1 - Real.cos h)))
      ∧ capVoronoiArea n R h * (2 * shape (Real.cos (2 * Real.pi / n)) (1 - Real.cos h))
        = n * (R ^ 2 * (1 - Real.cos h)
          * ((2 - (1 - Real.cos h)) * (1 - Real.cos (2 * Real.pi / n))))
      ∧ capArea n R h * 2
        = n * (R ^ 2 * (1 - Real.cos h)
          * shape (Real.cos (2 * Real.pi / n)) (1 - Real.cos h)) := by
  obtain ⟨hθ0, hθ1⟩ := rim_angle_mem hn
  obtain ⟨hc1, hc2⟩ := cos_strict hθ0 hθ1
  obtain ⟨hh1, hh2⟩ := cos_strict h0 h1
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hbk : ∀ k, dist (pole R) (rim n R h k) ^ 2 = 2 * R ^ 2 * (1 - Real.cos h) := by
    intro k
    unfold pole rim
    rw [dist_sq_spherePoint, Real.sin_zero, Real.cos_zero]
    ring
  have hak : ∀ k, dist (rim n R h k) (rim n R h (k + 1)) ^ 2
      = 2 * R ^ 2 * ((1 - Real.cos h) * (2 - (1 - Real.cos h))
        * (1 - Real.cos (2 * Real.pi / n))) := by
    intro k
    unfold rim
    rw [dist_sq_spherePoint,
      show 2 * Real.pi * (k : ℝ) / n - 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n
        = -(2 * Real.pi / n) by push_cast; ring, Real.cos_neg]
    linear_combination (-2 * R ^ 2 * Real.cos (2 * Real.pi / n))
      * Real.sin_sq_add_cos_sq h
  have hbb : ∀ k, dist (pole R) (rim n R h (k + 1)) = dist (pole R) (rim n R h k) := by
    intro k
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((hbk (k + 1)).trans (hbk k).symm)
  have key := fun k => isosceles_corner hR hc1 hc2 (by linarith : 0 < 1 - Real.cos h)
    (by linarith) dist_nonneg dist_nonneg (hak k) (hbk k)
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ k ∈ range n, angleOpp (dist (rim n R h k) (rim n R h (k + 1)))
        (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1)))
          = Real.arccos (Real.cos (2 * Real.pi / n)
            + (1 - Real.cos (2 * Real.pi / n)) / 2 * (1 - Real.cos h)) := fun k _ => by
      rw [hbb k]; exact (key k).1
    have hnn : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi := by field_simp
    unfold capDeficit
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
    linear_combination (-1 : ℝ) * hnn
  · have e : ∀ k ∈ range n, voronoiCorner (dist (rim n R h k) (rim n R h (k + 1)))
        (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1)))
          * (2 * shape (Real.cos (2 * Real.pi / n)) (1 - Real.cos h))
          = R ^ 2 * (1 - Real.cos h)
            * ((2 - (1 - Real.cos h)) * (1 - Real.cos (2 * Real.pi / n))) := fun k _ => by
      rw [hbb k]; exact (key k).2.1
    unfold capVoronoiArea
    rw [sum_mul, sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
  · have e : ∀ k ∈ range n, fourArea (dist (rim n R h k) (rim n R h (k + 1)))
        (dist (pole R) (rim n R h k)) (dist (pole R) (rim n R h (k + 1))) / 4
          = 2 * R ^ 2 * (1 - Real.cos h)
            * shape (Real.cos (2 * Real.pi / n)) (1 - Real.cos h) / 4 := fun k _ => by
      rw [hbb k, (key k).2.2]
    unfold capArea
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
    ring

theorem capVoronoiArea_pos {n : ℕ} (hn : 3 ≤ n) {R h : ℝ} (hR : 0 < R) (h0 : 0 < h)
    (h1 : h < Real.pi) : 0 < capVoronoiArea n R h := by
  obtain ⟨hθ0, hθ1⟩ := rim_angle_mem hn
  obtain ⟨hc1, hc2⟩ := cos_strict hθ0 hθ1
  obtain ⟨hh1, hh2⟩ := cos_strict h0 h1
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hS := shape_pos hc1 hc2 (by linarith : 0 ≤ 1 - Real.cos h) (by linarith)
  have hpos : 0 < capVoronoiArea n R h
      * (2 * shape (Real.cos (2 * Real.pi / n)) (1 - Real.cos h)) := by
    rw [(cap_formulas hn hR h0 h1).2.1]
    exact mul_pos hn0 (mul_pos (mul_pos (by positivity) (by linarith))
      (mul_pos (by linarith) (by linarith)))
  exact pos_of_mul_pos_left hpos (by positivity)

noncomputable def angleSlope (θ u : ℝ) : ℝ :=
  (θ - Real.arccos (Real.cos θ + (1 - Real.cos θ) / 2 * u)) / u

theorem tendsto_angleSlope {θ L : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi)
    (hL : L * (2 * Real.sin θ) = 1 - Real.cos θ) :
    Tendsto (angleSlope θ) (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨hc1, hc2⟩ := cos_strict h0 h1
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
      linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hs.le]
  have hin : HasDerivAt (fun u : ℝ => Real.cos θ + (1 - Real.cos θ) / 2 * u)
      ((1 - Real.cos θ) / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((1 - Real.cos θ) / 2)).const_add (Real.cos θ)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sin θ))
      (Real.cos θ + (1 - Real.cos θ) / 2 * 0) := by
    have := Real.hasDerivAt_arccos hc1.ne' hc2.ne
    rw [hsq] at this
    simpa using this
  have hd : HasDerivAt (fun u : ℝ => Real.arccos (Real.cos θ + (1 - Real.cos θ) / 2 * u))
      (-(1 / Real.sin θ) * ((1 - Real.cos θ) / 2)) 0 :=
    HasDerivAt.comp (h₂ := Real.arccos)
      (h := fun u : ℝ => Real.cos θ + (1 - Real.cos θ) / 2 * u) (0 : ℝ) harc hin
  have hs' := hs.ne'
  have hLv : -(-(1 / Real.sin θ) * ((1 - Real.cos θ) / 2)) = L := by
    rw [← hL]
    field_simp
  have hd' : HasDerivAt (fun u : ℝ => -Real.arccos (Real.cos θ + (1 - Real.cos θ) / 2 * u))
      L 0 := by
    have hneg := hd.neg
    rw [hLv] at hneg
    exact hneg
  have hθ : Real.arccos (Real.cos θ) = θ := Real.arccos_cos h0.le h1.le
  refine hd'.tendsto_slope_zero.congr fun u => ?_
  simp only [zero_add, mul_zero, add_zero, hθ, smul_eq_mul]
  unfold angleSlope
  rw [div_eq_inv_mul]
  ring

theorem tendsto_one_sub_cos :
    Tendsto (fun h : ℝ => 1 - Real.cos h) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun h : ℝ => 1 - Real.cos h := continuous_const.sub Real.continuous_cos
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with h hh
    have := (cos_strict hh.1 hh.2).2
    exact (sub_pos.2 this).ne'

theorem shape_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    shape (Real.cos θ) 0 = 2 * Real.sin θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  unfold shape
  rw [show (2 - 0) * (1 - Real.cos θ) * (4 - (2 - 0) * (1 - Real.cos θ))
      = (2 * Real.sin θ) ^ 2 by
    linear_combination (-4 : ℝ) * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq (by positivity)]

theorem continuous_shape (c : ℝ) : Continuous (shape c) := by
  unfold shape
  fun_prop

theorem voronoiCurvature_tendsto {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) :
    Tendsto (voronoiCurvature n R) (𝓝[>] 0) (𝓝 (1 / R ^ 2)) := by
  obtain ⟨hθ0, hθ1⟩ := rim_angle_mem hn
  have hform := fun h (hh : h ∈ Set.Ioo 0 Real.pi) => cap_formulas hn hR hh.1 hh.2
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi / n := ⟨_, rfl⟩
  rw [← hθ] at hθ0 hθ1 hform
  obtain ⟨hc1, hc2⟩ := cos_strict hθ0 hθ1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hs' := hs.ne'
  have hR' := hR.ne'
  have h1c : 0 < 1 - Real.cos θ := by linarith
  have hA : Tendsto (fun h => angleSlope θ (1 - Real.cos h)) (𝓝[>] 0)
      (𝓝 ((1 - Real.cos θ) / (2 * Real.sin θ))) :=
    (tendsto_angleSlope hθ0 hθ1 (by field_simp)).comp tendsto_one_sub_cos
  have hne : R ^ 2 * ((2 - 0) * (1 - Real.cos θ)) ≠ 0 :=
    (mul_pos (pow_pos hR 2) (mul_pos (by norm_num) h1c)).ne'
  have hden : Continuous fun u : ℝ => R ^ 2 * ((2 - u) * (1 - Real.cos θ)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul continuous_const)
  have hcont : ContinuousAt (fun u : ℝ => 2 * shape (Real.cos θ) u
      / (R ^ 2 * ((2 - u) * (1 - Real.cos θ)))) 0 :=
    ContinuousAt.div (continuousAt_const.mul (continuous_shape _).continuousAt)
      hden.continuousAt hne
  have hB : Tendsto (fun h => 2 * shape (Real.cos θ) (1 - Real.cos h)
      / (R ^ 2 * ((2 - (1 - Real.cos h)) * (1 - Real.cos θ))))
      (𝓝[>] 0) (𝓝 (2 * shape (Real.cos θ) 0 / (R ^ 2 * ((2 - 0) * (1 - Real.cos θ))))) :=
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).comp tendsto_one_sub_cos
  have hval : (1 - Real.cos θ) / (2 * Real.sin θ)
      * (2 * shape (Real.cos θ) 0 / (R ^ 2 * ((2 - 0) * (1 - Real.cos θ)))) = 1 / R ^ 2 := by
    have alg : ∀ q s : ℝ, q ≠ 0 → s ≠ 0 →
        q / (2 * s) * (2 * (2 * s) / (R ^ 2 * ((2 - 0) * q))) = 1 / R ^ 2 := by
      intro q s hq hs0
      rw [sub_zero]
      field_simp
    rw [shape_zero hθ0 hθ1]
    exact alg _ _ h1c.ne' hs'
  have hP := hA.mul hB
  rw [hval] at hP
  have alg : ∀ T S u p q : ℝ, S ≠ 0 → u ≠ 0 → p ≠ 0 → q ≠ 0 →
      T / u * (2 * S / (R ^ 2 * (p * q))) = n * T / (n * (R ^ 2 * u * (p * q)) / (2 * S)) := by
    intro T S u p q hS hu hp hq
    field_simp
  refine hP.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with h hh
  obtain ⟨hh1, hh2⟩ := cos_strict hh.1 hh.2
  obtain ⟨hD, hV, _⟩ := hform h hh
  have hS := shape_pos hc1 hc2 (by linarith : 0 ≤ 1 - Real.cos h) (by linarith)
  have hu : 0 < 1 - Real.cos h := by linarith
  have hp : 0 < 2 - (1 - Real.cos h) := by linarith
  unfold voronoiCurvature angleSlope
  rw [hD, eq_div_of_mul_eq (mul_pos two_pos hS).ne' hV]
  exact alg _ _ _ _ _ hS.ne' hu.ne' hp.ne' h1c.ne'

theorem barycentricCurvature_tendsto {n : ℕ} (hn : 3 ≤ n) {R L : ℝ} (hR : 0 < R)
    (hL : L * (2 * (1 + Real.cos (2 * Real.pi / n)) * R ^ 2) = 3) :
    Tendsto (barycentricCurvature n R) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨hθ0, hθ1⟩ := rim_angle_mem hn
  have hform := fun h (hh : h ∈ Set.Ioo 0 Real.pi) => cap_formulas hn hR hh.1 hh.2
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi / n := ⟨_, rfl⟩
  rw [← hθ] at hθ0 hθ1 hform hL
  obtain ⟨hc1, hc2⟩ := cos_strict hθ0 hθ1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hs' := hs.ne'
  have hR' := hR.ne'
  have h1c : 0 < 1 - Real.cos θ := by linarith
  have h1c' : 0 < 1 + Real.cos θ := by linarith
  have hA : Tendsto (fun h => angleSlope θ (1 - Real.cos h)) (𝓝[>] 0)
      (𝓝 ((1 - Real.cos θ) / (2 * Real.sin θ))) :=
    (tendsto_angleSlope hθ0 hθ1 (by field_simp)).comp tendsto_one_sub_cos
  have hne : R ^ 2 * shape (Real.cos θ) 0 ≠ 0 := by
    rw [shape_zero hθ0 hθ1]
    positivity
  have hcont : ContinuousAt (fun u : ℝ => 6 / (R ^ 2 * shape (Real.cos θ) u)) 0 :=
    ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuous_shape _).continuousAt) hne
  have hB : Tendsto (fun h => 6 / (R ^ 2 * shape (Real.cos θ) (1 - Real.cos h)))
      (𝓝[>] 0) (𝓝 (6 / (R ^ 2 * shape (Real.cos θ) 0))) :=
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).comp tendsto_one_sub_cos
  have hval : (1 - Real.cos θ) / (2 * Real.sin θ)
      * (6 / (R ^ 2 * shape (Real.cos θ) 0)) = L := by
    rw [shape_zero hθ0 hθ1, div_mul_div_comm, div_eq_iff (by positivity)]
    refine mul_right_cancel₀ h1c'.ne' ?_
    linear_combination (-2 * Real.sin θ ^ 2) * hL
      + (-6 : ℝ) * Real.sin_sq_add_cos_sq θ
  have hP := hA.mul hB
  rw [hval] at hP
  have alg : ∀ T S u : ℝ, S ≠ 0 → u ≠ 0 →
      T / u * (6 / (R ^ 2 * S)) = n * T / (n * (R ^ 2 * u * S) / 2 / 3) := by
    intro T S u hS hu
    field_simp
    ring
  refine hP.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with h hh
  obtain ⟨hh1, hh2⟩ := cos_strict hh.1 hh.2
  obtain ⟨hD, _, hV⟩ := hform h hh
  have hS := shape_pos hc1 hc2 (by linarith : 0 ≤ 1 - Real.cos h) (by linarith)
  have hu : 0 < 1 - Real.cos h := by linarith
  unfold barycentricCurvature angleSlope
  rw [hD, eq_div_of_mul_eq two_ne_zero hV]
  exact alg _ _ _ hS.ne' hu.ne'

theorem barycentricCurvature_square_limit {R : ℝ} (hR : 0 < R) :
    Tendsto (barycentricCurvature 4 R) (𝓝[>] 0) (𝓝 (3 / (2 * R ^ 2))) := by
  refine barycentricCurvature_tendsto (by norm_num) hR ?_
  rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two,
    add_zero, mul_one]
  exact div_mul_cancel₀ 3 (mul_pos two_pos (pow_pos hR 2)).ne'

theorem barycentricCurvature_square_not_tendsto {R : ℝ} (hR : 0 < R) :
    ¬ Tendsto (barycentricCurvature 4 R) (𝓝[>] 0) (𝓝 (1 / R ^ 2)) := by
  intro h
  have he := tendsto_nhds_unique h (barycentricCurvature_square_limit hR)
  have hR2 : 0 < R ^ 2 := by positivity
  rw [div_eq_div_iff hR2.ne' (by positivity)] at he
  linarith

end Sphere

assert_no_sorry angle_sum
assert_pure_kernel angle_sum
assert_no_sorry cornerAngle_dist
assert_pure_kernel cornerAngle_dist
assert_no_sorry regge_gauss_bonnet
assert_pure_kernel regge_gauss_bonnet
assert_no_sorry tendsto_totalDeficit
assert_pure_kernel tendsto_totalDeficit
assert_no_sorry tetrahedron_deficit
assert_pure_kernel tetrahedron_deficit
assert_no_sorry tetrahedron_total
assert_pure_kernel tetrahedron_total
assert_no_sorry sevenVertexTorus_deficit
assert_pure_kernel sevenVertexTorus_deficit
assert_no_sorry voronoiCurvature_tendsto
assert_pure_kernel voronoiCurvature_tendsto
assert_no_sorry barycentricCurvature_square_not_tendsto
assert_pure_kernel barycentricCurvature_square_not_tendsto

end PhysProof.Pregeometry.ReggeSurface
