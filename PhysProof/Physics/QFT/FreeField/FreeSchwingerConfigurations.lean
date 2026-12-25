import Mathlib
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy

/-! Free Schwinger Configurations — Volume-preserving coordinates on configurations: separate points, two groups of points, and maps applied to each point. -/

noncomputable section
open MeasureTheory

namespace PhysProof.FreeSchwinger
open OSSchwartz

theorem measurePreserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry ι κ ℝ).symm
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s _
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext x
    simp [Set.mem_pi, MeasurableEquiv.curry, Function.uncurry]
  rw [he, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ => (volume : Measure ℝ) (s p))).symm

theorem measurePreserving_reindex {ι κ A : Type*} [Fintype ι] [Fintype κ] [MeasureSpace A]
    [SigmaFinite (volume : Measure A)] (e : ι ≃ κ) :
    MeasurePreserving (fun (x : κ → A) (i : ι) => x (e i)) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => A) e.symm
  have hf : (fun (x : κ → A) (i : ι) => x (e i)) =
      MeasurableEquiv.piCongrLeft (fun _ : ι => A) e.symm := by
    funext x i
    have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => A) e.symm x (e i)
    rw [Equiv.symm_apply_apply] at h2
    exact h2.symm
  rw [hf]
  exact h

def coordinateIndex (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) where
  toFun p := ⟨4 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
  invFun i := (⟨(i : ℕ) / 4, by omega⟩, ⟨(i : ℕ) % 4, by omega⟩)
  left_inv p := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (4 * (p.1 : ℕ) + (p.2 : ℕ)) / 4 = (p.1 : ℕ)
      omega
    · show (4 * (p.1 : ℕ) + (p.2 : ℕ)) % 4 = (p.2 : ℕ)
      omega
  right_inv i := Fin.ext (by
    show 4 * ((i : ℕ) / 4) + (i : ℕ) % 4 = (i : ℕ)
    omega)

theorem measurePreserving_point (n : ℕ) :
    MeasurePreserving (fun x : Configuration n => point x) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (4 * n))
  have h2 := measurePreserving_reindex (A := ℝ) (coordinateIndex n)
  have h3 := measurePreserving_curry (Fin n) (Fin 4)
  have h4 := volume_preserving_pi (fun _ : Fin n => PiLp.volume_preserving_toLp (Fin 4))
  exact h4.comp (h3.comp (h2.comp h1))

def pointsEquiv (n : ℕ) : Configuration n ≃ᵐ (Fin n → Spacetime) where
  toFun x := point x
  invFun p := assemble p
  left_inv x := assemble_point x
  right_inv p := funext fun i => point_assemble p i
  measurable_toFun := (measurePreserving_point n).measurable
  measurable_invFun := by
    unfold assemble
    refine (PiLp.volume_preserving_toLp (Fin (4 * n))).measurable.comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    have h := (PiLp.volume_preserving_ofLp (Fin 4)).measurable
    exact (measurable_pi_apply _).comp (h.comp (measurable_pi_apply _))

theorem measurePreserving_pointsEquiv (n : ℕ) : MeasurePreserving (pointsEquiv n) :=
  measurePreserving_point n

theorem measurable_point {n : ℕ} (i : Fin n) : Measurable fun x : Configuration n => point x i :=
  (measurable_pi_apply i).comp (measurePreserving_point n).measurable

theorem measurable_time : Measurable time := by
  unfold time
  exact (measurable_pi_apply (0 : Fin 4)).comp
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable

theorem measurePreserving_pointwise {n : ℕ} {T : Spacetime → Spacetime}
    (hT : MeasurePreserving T) :
    MeasurePreserving fun x : Configuration n => assemble fun i => T (point x i) :=
  ((measurePreserving_pointsEquiv n).symm (pointsEquiv n)).comp
    ((volume_preserving_pi fun _ : Fin n => hT).comp (measurePreserving_point n))

theorem norm_sq_eq_sum_point {n : ℕ} (x : Configuration n) :
    ‖x‖ ^ 2 = ∑ i, ‖point x i‖ ^ 2 := by
  have h : ∀ i : Fin n, ‖point x i‖ ^ 2 =
      ∑ μ : Fin 4, x (coordinateIndex n (i, μ)) ^ 2 := by
    intro i
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun i _ => h i,
    ← Fintype.sum_prod_type (f := fun p : Fin n × Fin 4 => x (coordinateIndex n p) ^ 2)]
  exact (Equiv.sum_comp (coordinateIndex n) fun i => x i ^ 2).symm

theorem norm_point_le {n : ℕ} (x : Configuration n) (i : Fin n) : ‖point x i‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_point]
  exact Finset.single_le_sum (f := fun i => ‖point x i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

def groupIndex (j k : ℕ) : Fin (4 * j) ⊕ Fin (4 * k) ≃ Fin (4 * (j + k)) :=
  finSumFinEquiv.trans (finCongr (Nat.mul_add 4 j k).symm)

theorem measurePreserving_groups (j k : ℕ) :
    MeasurePreserving (fun x : Configuration (j + k) => (firstPoints x, lastPoints x)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (4 * (j + k)))
  have h2 := measurePreserving_reindex (A := ℝ) (groupIndex j k)
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (4 * j) ⊕ Fin (4 * k) => ℝ)
  have h4 := (PiLp.volume_preserving_toLp (Fin (4 * j))).prod
    (PiLp.volume_preserving_toLp (Fin (4 * k)))
  exact h4.comp (h3.comp (h2.comp h1))

def reflectPoint : Spacetime ≃ₗᵢ[ℝ] Spacetime where
  toFun := timeReflectSpacetime
  invFun := timeReflectSpacetime
  left_inv := timeReflectSpacetime_involutive
  right_inv := timeReflectSpacetime_involutive
  map_add' x y := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    funext i
    rw [timeReflectSpacetime_coord]
    change (if (i : ℕ) = 0 then
        -(WithLp.equiv 2 (Fin 4 → ℝ) x i + WithLp.equiv 2 (Fin 4 → ℝ) y i)
      else WithLp.equiv 2 (Fin 4 → ℝ) x i + WithLp.equiv 2 (Fin 4 → ℝ) y i) =
      WithLp.equiv 2 (Fin 4 → ℝ) (timeReflectSpacetime x) i +
        WithLp.equiv 2 (Fin 4 → ℝ) (timeReflectSpacetime y) i
    rw [timeReflectSpacetime_coord, timeReflectSpacetime_coord]
    split_ifs <;> ring
  map_smul' c x := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    funext i
    rw [timeReflectSpacetime_coord]
    change (if (i : ℕ) = 0 then -(c * WithLp.equiv 2 (Fin 4 → ℝ) x i)
      else c * WithLp.equiv 2 (Fin 4 → ℝ) x i) =
      c * WithLp.equiv 2 (Fin 4 → ℝ) (timeReflectSpacetime x) i
    rw [timeReflectSpacetime_coord]
    split_ifs <;> ring
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := timeReflectSpacetime_coord x i
    change (WithLp.equiv 2 (Fin 4 → ℝ) (timeReflectSpacetime x) i) ^ 2 =
      (WithLp.equiv 2 (Fin 4 → ℝ) x i) ^ 2
    rw [h]
    split_ifs <;> ring

theorem reflectPoint_apply (u : Spacetime) : reflectPoint u = timeReflectSpacetime u := rfl

theorem time_reflectPoint (u : Spacetime) : time (reflectPoint u) = -time u := by
  have h := timeReflectSpacetime_coord u 0
  exact h.trans (if_pos rfl)

theorem point_timeReflectConfig {n : ℕ} (x : Configuration n) (i : Fin n) :
    point (timeReflectConfig n x) i = reflectPoint (point x i) := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord, timeReflectConfig_coord, reflectPoint_apply, timeReflectSpacetime_coord,
    point_coord]
  have h : (4 * (i : ℕ) + (μ : ℕ)) % 4 = (μ : ℕ) := by omega
  simp only [h]

theorem timeReflectConfig_eq {n : ℕ} (x : Configuration n) :
    timeReflectConfig n x = assemble fun i => reflectPoint (point x i) := by
  rw [← assemble_point (timeReflectConfig n x)]
  exact congrArg assemble (funext fun i => point_timeReflectConfig x i)

theorem measurePreserving_timeReflectConfig (n : ℕ) :
    MeasurePreserving (timeReflectConfig n) := by
  rw [show timeReflectConfig n = _ from funext timeReflectConfig_eq]
  exact measurePreserving_pointwise reflectPoint.measurePreserving

theorem point_blockPermConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Configuration n)
    (i : Fin n) : point (blockPermConfig n σ x) i = point x (σ.symm i) := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord, blockPermConfig_coord, point_coord]
  have h1 : (4 * (i : ℕ) + (μ : ℕ)) / 4 = (i : ℕ) := by omega
  have h2 : (4 * (i : ℕ) + (μ : ℕ)) % 4 = (μ : ℕ) := by omega
  simp only [h1, h2]

theorem measurePreserving_blockPermConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (blockPermConfig n σ) := by
  have h : blockPermConfig n σ =
      (pointsEquiv n).symm ∘ (fun (p : Fin n → Spacetime) i => p (σ.symm i)) ∘
        fun x : Configuration n => point x := by
    funext x
    rw [← assemble_point (blockPermConfig n σ x)]
    exact congrArg assemble (funext fun i => point_blockPermConfig σ x i)
  rw [h]
  exact ((measurePreserving_pointsEquiv n).symm (pointsEquiv n)).comp
    ((measurePreserving_reindex (A := Spacetime) σ.symm).comp (measurePreserving_point n))

theorem point_sub_blockDisp {n : ℕ} (x : Configuration n) (a : Spacetime) (i : Fin n) :
    point (x - blockDisp n a) i = point x i - a := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord]
  change WithLp.equiv 2 (Fin (4 * n) → ℝ) x _ - WithLp.equiv 2 (Fin (4 * n) → ℝ) (blockDisp n a) _ =
    WithLp.equiv 2 (Fin 4 → ℝ) (point x i) μ - WithLp.equiv 2 (Fin 4 → ℝ) a μ
  rw [blockDisp_coord, point_coord]
  have h : (4 * (i : ℕ) + (μ : ℕ)) % 4 = (μ : ℕ) := by omega
  simp only [h]

end PhysProof.FreeSchwinger
