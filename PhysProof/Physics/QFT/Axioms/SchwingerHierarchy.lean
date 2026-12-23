import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal
import PhysProof.Physics.QFT.Axioms.SchwartzTestFunctions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PhysProof.Util.AssertPureKernel

/-! Schwinger Hierarchies — The Osterwalder-Schrader axioms with linear growth for one scalar field, a mass gap condition, and the analytic link to Wightman functions. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology SchwartzMap

namespace PhysProof.OSSchwartz

abbrev Hierarchy : Type := (n : ℕ) → Functional n

section configurations

variable {n j k : ℕ}

def time (p : Spacetime) : ℝ := WithLp.equiv 2 (Fin 4 → ℝ) p 0

def point (x : Configuration n) (i : Fin n) : Spacetime :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * (i : ℕ) + (μ : ℕ), by omega⟩

theorem point_coord (x : Configuration n) (i : Fin n) (μ : Fin 4) :
    WithLp.equiv 2 (Fin 4 → ℝ) (point x i) μ =
      WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * (i : ℕ) + (μ : ℕ), by omega⟩ := by
  unfold point
  rw [Equiv.apply_symm_apply]

def assemble (p : Fin n → Spacetime) : Configuration n :=
  (WithLp.equiv 2 (Fin (4 * n) → ℝ)).symm fun i =>
    WithLp.equiv 2 (Fin 4 → ℝ) (p ⟨(i : ℕ) / 4, by omega⟩) ⟨(i : ℕ) % 4, by omega⟩

theorem assemble_coord (p : Fin n → Spacetime) (i : Fin (4 * n)) :
    WithLp.equiv 2 (Fin (4 * n) → ℝ) (assemble p) i =
      WithLp.equiv 2 (Fin 4 → ℝ) (p ⟨(i : ℕ) / 4, by omega⟩) ⟨(i : ℕ) % 4, by omega⟩ := by
  unfold assemble
  rw [Equiv.apply_symm_apply]

theorem point_assemble (p : Fin n → Spacetime) (i : Fin n) : point (assemble p) i = p i := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord, assemble_coord]
  have hi : (⟨(4 * (i : ℕ) + (μ : ℕ)) / 4, by omega⟩ : Fin n) = i := Fin.ext (by
    show (4 * (i : ℕ) + (μ : ℕ)) / 4 = (i : ℕ)
    omega)
  have hμ : (⟨(4 * (i : ℕ) + (μ : ℕ)) % 4, by omega⟩ : Fin 4) = μ := Fin.ext (by
    show (4 * (i : ℕ) + (μ : ℕ)) % 4 = (μ : ℕ)
    omega)
  exact congrArg₂ (fun (a : Fin n) (b : Fin 4) => WithLp.equiv 2 (Fin 4 → ℝ) (p a) b) hi hμ

theorem assemble_point (x : Configuration n) : assemble (point x) = x := by
  apply (WithLp.equiv 2 (Fin (4 * n) → ℝ)).injective
  funext i
  rw [assemble_coord, point_coord]
  refine congrArg (WithLp.equiv 2 (Fin (4 * n) → ℝ) x) (Fin.ext ?_)
  show 4 * ((i : ℕ) / 4) + (i : ℕ) % 4 = (i : ℕ)
  omega

theorem time_point (x : Configuration n) (i : Fin n) :
    time (point x i) = WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * (i : ℕ), by omega⟩ :=
  (point_coord x i 0).trans (congrArg (WithLp.equiv 2 (Fin (4 * n) → ℝ) x) (Fin.ext (by
    show 4 * (i : ℕ) + ((0 : Fin 4) : ℕ) = 4 * (i : ℕ)
    simp)))

theorem time_point_timeReflectConfig (x : Configuration n) (i : Fin n) :
    time (point (timeReflectConfig n x) i) = -time (point x i) := by
  have h : ((⟨4 * (i : ℕ), by omega⟩ : Fin (4 * n)) : ℕ) % 4 = 0 := by
    show 4 * (i : ℕ) % 4 = 0
    omega
  rw [time_point, time_point, timeReflectConfig_coord, ite_eq_left h]

def firstPoints (x : Configuration (j + k)) : Configuration j :=
  (WithLp.equiv 2 (Fin (4 * j) → ℝ)).symm fun i =>
    WithLp.equiv 2 (Fin (4 * (j + k)) → ℝ) x ⟨(i : ℕ), by omega⟩

theorem firstPoints_coord (x : Configuration (j + k)) (i : Fin (4 * j)) :
    WithLp.equiv 2 (Fin (4 * j) → ℝ) (firstPoints x) i =
      WithLp.equiv 2 (Fin (4 * (j + k)) → ℝ) x ⟨(i : ℕ), by omega⟩ := by
  unfold firstPoints
  rw [Equiv.apply_symm_apply]

def lastPoints (x : Configuration (j + k)) : Configuration k :=
  (WithLp.equiv 2 (Fin (4 * k) → ℝ)).symm fun i =>
    WithLp.equiv 2 (Fin (4 * (j + k)) → ℝ) x ⟨4 * j + (i : ℕ), by omega⟩

theorem lastPoints_coord (x : Configuration (j + k)) (i : Fin (4 * k)) :
    WithLp.equiv 2 (Fin (4 * k) → ℝ) (lastPoints x) i =
      WithLp.equiv 2 (Fin (4 * (j + k)) → ℝ) x ⟨4 * j + (i : ℕ), by omega⟩ := by
  unfold lastPoints
  rw [Equiv.apply_symm_apply]

theorem point_firstPoints (x : Configuration (j + k)) (i : Fin j) :
    point (firstPoints x) i = point x (Fin.castAdd k i) := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord, firstPoints_coord, point_coord]
  rfl

theorem point_lastPoints (x : Configuration (j + k)) (i : Fin k) :
    point (lastPoints x) i = point x (Fin.natAdd j i) := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext μ
  rw [point_coord, lastPoints_coord, point_coord]
  refine congrArg (WithLp.equiv 2 (Fin (4 * (j + k)) → ℝ) x) (Fin.ext ?_)
  show 4 * j + (4 * (i : ℕ) + (μ : ℕ)) = 4 * (j + (i : ℕ)) + (μ : ℕ)
  omega

def firstPointsCLM (j k : ℕ) : Configuration (j + k) →L[ℝ] Configuration j :=
  LinearMap.toContinuousLinearMap
    { toFun := firstPoints
      map_add' := fun x y => by
        apply (WithLp.equiv 2 (Fin (4 * j) → ℝ)).injective
        funext i
        rw [firstPoints_coord]
        rfl
      map_smul' := fun c x => by
        apply (WithLp.equiv 2 (Fin (4 * j) → ℝ)).injective
        funext i
        rw [firstPoints_coord]
        rfl }

def lastPointsCLM (j k : ℕ) : Configuration (j + k) →L[ℝ] Configuration k :=
  LinearMap.toContinuousLinearMap
    { toFun := lastPoints
      map_add' := fun x y => by
        apply (WithLp.equiv 2 (Fin (4 * k) → ℝ)).injective
        funext i
        rw [lastPoints_coord]
        rfl
      map_smul' := fun c x => by
        apply (WithLp.equiv 2 (Fin (4 * k) → ℝ)).injective
        funext i
        rw [lastPoints_coord]
        rfl }

theorem norm_sq_eq_first_add_last (x : Configuration (j + k)) :
    ‖x‖ ^ 2 = ‖firstPoints x‖ ^ 2 + ‖lastPoints x‖ ^ 2 := by
  have h : 4 * j + 4 * k = 4 * (j + k) := (Nat.mul_add 4 j k).symm
  have hsum : ∑ i : Fin (4 * (j + k)), x i ^ 2 =
      ∑ i : Fin (4 * j + 4 * k), x (finCongr h i) ^ 2 :=
    (Equiv.sum_comp (finCongr h) fun i => x i ^ 2).symm
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, hsum, Fin.sum_univ_add]
  rfl

theorem one_add_norm_le (x : Configuration (j + k)) :
    1 + ‖x‖ ≤ (1 + ‖firstPoints x‖) * (1 + ‖lastPoints x‖) := by
  have ha : 0 ≤ ‖firstPoints x‖ := norm_nonneg _
  have hb : 0 ≤ ‖lastPoints x‖ := norm_nonneg _
  have hab : 0 ≤ ‖firstPoints x‖ * ‖lastPoints x‖ := mul_nonneg ha hb
  have h : ‖x‖ ≤ ‖firstPoints x‖ + ‖lastPoints x‖ := by
    refine (sq_le_sq₀ (norm_nonneg x) (add_nonneg ha hb)).mp ?_
    rw [norm_sq_eq_first_add_last]
    nlinarith
  nlinarith

end configurations

section products

theorem exists_weighted_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : SchwartzMap E ℝ) (L : F →L[ℝ] E) (p i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : F,
      (1 + ‖L x‖) ^ p * ‖iteratedFDeriv ℝ i (fun y => φ (L y)) x‖ ≤ C := by
  refine ⟨2 ^ p * (Finset.Iic (p, i)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ * ‖L‖ ^ i,
    mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) (by positivity), fun x => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, i)) (k := p) (n := i)
    le_rfl le_rfl φ (L x)
  have h2 : ‖iteratedFDeriv ℝ i (fun y => φ (L y)) x‖ ≤
      ‖iteratedFDeriv ℝ i φ (L x)‖ * ‖L‖ ^ i := by
    have h := L.iteratedFDeriv_comp_right (φ.smooth ⊤) x (i := i) (mod_cast le_top)
    have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i φ (L x)) fun _ : Fin i => L
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    exact (congrArg norm h).trans_le h3
  calc (1 + ‖L x‖) ^ p * ‖iteratedFDeriv ℝ i (fun y => φ (L y)) x‖
      ≤ (1 + ‖L x‖) ^ p * (‖iteratedFDeriv ℝ i φ (L x)‖ * ‖L‖ ^ i) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((1 + ‖L x‖) ^ p * ‖iteratedFDeriv ℝ i φ (L x)‖) * ‖L‖ ^ i := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

variable {n j k : ℕ}

theorem exists_schwartz_product (f : Test j) (g : Test k) :
    ∃ h : Test (j + k), ∀ x, h x = f (firstPoints x) * g (lastPoints x) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) fun x : Configuration (j + k) => f (firstPoints x) :=
    (f.smooth ⊤).comp (firstPointsCLM j k).contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun x : Configuration (j + k) => g (lastPoints x) :=
    (g.smooth ⊤).comp (lastPointsCLM j k).contDiff
  refine ⟨⟨fun x => f (firstPoints x) * g (lastPoints x), hf.mul hg, fun p l => ?_⟩, fun x => rfl⟩
  have hbf := fun i : ℕ => exists_weighted_bound f (firstPointsCLM j k) p i
  have hbg := fun i : ℕ => exists_weighted_bound g (lastPointsCLM j k) p i
  choose Cf hCf0 hCf using hbf
  choose Cg hCg0 hCg using hbg
  refine ⟨∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * Cf i * Cg (l - i), fun x => ?_⟩
  have hfi : ∀ i, (1 + ‖firstPoints x‖) ^ p *
      ‖iteratedFDeriv ℝ i (fun y : Configuration (j + k) => f (firstPoints y)) x‖ ≤ Cf i :=
    fun i => hCf i x
  have hgi : ∀ i, (1 + ‖lastPoints x‖) ^ p *
      ‖iteratedFDeriv ℝ i (fun y : Configuration (j + k) => g (lastPoints y)) x‖ ≤ Cg i :=
    fun i => hCg i x
  have hnorm : ‖x‖ ^ p ≤ (1 + ‖firstPoints x‖) ^ p * (1 + ‖lastPoints x‖) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg x)
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_norm_le x)) p
  have hleibniz : ‖iteratedFDeriv ℝ l (fun y : Configuration (j + k) =>
      f (firstPoints y) * g (lastPoints y)) x‖ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y : Configuration (j + k) => f (firstPoints y)) x‖ *
          ‖iteratedFDeriv ℝ (l - i) (fun y : Configuration (j + k) => g (lastPoints y)) x‖ :=
    norm_iteratedFDeriv_mul_le hf hg x (n := l) (mod_cast le_top)
  calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ l (fun y : Configuration (j + k) =>
        f (firstPoints y) * g (lastPoints y)) x‖
      ≤ ((1 + ‖firstPoints x‖) ^ p * (1 + ‖lastPoints x‖) ^ p) *
          ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y : Configuration (j + k) => f (firstPoints y)) x‖ *
              ‖iteratedFDeriv ℝ (l - i) (fun y : Configuration (j + k) =>
                g (lastPoints y)) x‖ :=
        mul_le_mul hnorm hleibniz (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ((1 + ‖firstPoints x‖) ^ p *
            ‖iteratedFDeriv ℝ i (fun y : Configuration (j + k) => f (firstPoints y)) x‖) *
              ((1 + ‖lastPoints x‖) ^ p * ‖iteratedFDeriv ℝ (l - i)
                (fun y : Configuration (j + k) => g (lastPoints y)) x‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul (mul_le_mul_of_nonneg_left (hfi i) (Nat.cast_nonneg _)) (hgi (l - i))
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hCf0 i))

def IsReflectedProduct (f : Test j) (g : Test k) (h : Test (j + k)) : Prop :=
  ∀ x, h x = f (timeReflectConfig j (firstPoints x)) * g (lastPoints x)

theorem exists_reflectedProduct (f : Test j) (g : Test k) :
    ∃ h : Test (j + k), IsReflectedProduct f g h :=
  exists_schwartz_product (timeReflect f) g

theorem IsReflectedProduct.unique {f : Test j} {g : Test k} {h h' : Test (j + k)}
    (hh : IsReflectedProduct f g h) (hh' : IsReflectedProduct f g h') : h = h' :=
  DFunLike.ext _ _ fun x => (hh x).trans (hh' x).symm

theorem tsupport_reflectedProduct_subset {f : Test j} {g : Test k} {h : Test (j + k)}
    (hh : IsReflectedProduct f g h) {x : Configuration (j + k)} (hx : x ∈ tsupport h) :
    timeReflectConfig j (firstPoints x) ∈ tsupport f ∧ lastPoints x ∈ tsupport g := by
  have hclosed : IsClosed {y : Configuration (j + k) |
      timeReflectConfig j (firstPoints y) ∈ tsupport f ∧ lastPoints y ∈ tsupport g} :=
    ((isClosed_tsupport f).preimage
      ((timeReflectCLE j).continuous.comp (firstPointsCLM j k).continuous)).inter
        ((isClosed_tsupport g).preimage (lastPointsCLM j k).continuous)
  have hsub : Function.support h ⊆ {y : Configuration (j + k) |
      timeReflectConfig j (firstPoints y) ∈ tsupport f ∧ lastPoints y ∈ tsupport g} := by
    intro y hy
    have hne : f (timeReflectConfig j (firstPoints y)) * g (lastPoints y) ≠ 0 := by
      rw [← hh y]
      exact hy
    exact ⟨subset_tsupport f (left_ne_zero_of_mul hne),
      subset_tsupport g (right_ne_zero_of_mul hne)⟩
  exact closure_minimal hsub hclosed hx

theorem hasCompactSupport_reflectedProduct {f : Test j} {g : Test k} {h : Test (j + k)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hh : IsReflectedProduct f g h) :
    HasCompactSupport h := by
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp
    (hf.isCompact.image (timeReflectCLE j).continuous).isBounded
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hg.isCompact.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport h)
    (isBounded_iff_forall_norm_le.mpr ⟨(1 + A) * (1 + B), fun x hx => ?_⟩)
  obtain ⟨h1, h2⟩ := tsupport_reflectedProduct_subset hh hx
  have ha : ‖firstPoints x‖ ≤ A :=
    hA _ ⟨timeReflectConfig j (firstPoints x), h1, timeReflectConfig_involutive j _⟩
  have hb : ‖lastPoints x‖ ≤ B := hB _ h2
  have ha0 : 0 ≤ ‖firstPoints x‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖lastPoints x‖ := norm_nonneg _
  calc ‖x‖ ≤ 1 + ‖x‖ := by linarith
    _ ≤ (1 + ‖firstPoints x‖) * (1 + ‖lastPoints x‖) := one_add_norm_le x
    _ ≤ (1 + A) * (1 + B) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

end products

section statement

variable {n : ℕ}

def schwartzSize (r : ℕ) (f : Test n) : ℝ :=
  (Finset.Iic (r, r)).sup (schwartzSeminormFamily ℝ (Configuration n) ℝ) f

theorem schwartzSize_nonneg (r : ℕ) (f : Test n) : 0 ≤ schwartzSize r f :=
  apply_nonneg ((Finset.Iic (r, r)).sup (schwartzSeminormFamily ℝ (Configuration n) ℝ)) f

theorem abs_apply_le_schwartzSize (r : ℕ) (f : Test n) (x : Configuration n) :
    |f x| ≤ schwartzSize r f := by
  have h1 : ‖f x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := SchwartzMap.norm_le_seminorm ℝ f x
  have h2 : schwartzSeminormFamily ℝ (Configuration n) ℝ (0, 0) ≤
      (Finset.Iic (r, r)).sup (schwartzSeminormFamily ℝ (Configuration n) ℝ) :=
    Finset.le_sup (f := schwartzSeminormFamily ℝ (Configuration n) ℝ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, Nat.zero_le r⟩))
  exact h1.trans (h2 f)

def VanishesAtCoincidence (f : Test n) : Prop :=
  ∀ x : Configuration n, (∃ i j : Fin n, i ≠ j ∧ point x i = point x j) →
    ∀ l : ℕ, iteratedFDeriv ℝ l f x = 0

def TimeOrdered (f : Test n) : Prop :=
  ∀ x : Configuration n, f x ≠ 0 → ∀ i j : Fin n, i < j → time (point x i) < time (point x j)

def PositiveTimeOrdered (f : Test n) : Prop := SupportedInPositiveTime f ∧ TimeOrdered f

theorem positiveTimeOrdered_of_tsupport {f : Test 1}
    (hf : ∀ x ∈ tsupport f, 0 < time (point x 0)) : PositiveTimeOrdered f := by
  refine ⟨fun x ⟨k, hk⟩ => ?_, fun x _ i j hij => absurd (Subsingleton.elim i j) hij.ne⟩
  by_contra hne
  have h := hf x (subset_tsupport f hne)
  rw [time_point] at h
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  exact absurd h (not_lt.mpr hk)

structure OSAxioms (S : Hierarchy) : Prop where
  normalized : Normalized S
  linear_growth : ∃ (r : ℕ) (α : ℝ) (β : ℕ), ∀ (n : ℕ) (f : Test n), VanishesAtCoincidence f →
    |S n f| ≤ α * (n.factorial : ℝ) ^ β * schwartzSize (n * r) f
  translation_invariant : ∀ (n : ℕ) (a : Spacetime) (f : Test n), VanishesAtCoincidence f →
    S n (blockTranslate a f) = S n f
  rotation_invariant : ∀ (n : ℕ) (R : Spacetime ≃ₗᵢ[ℝ] Spacetime),
    LinearMap.det (R.toLinearEquiv : Spacetime →ₗ[ℝ] Spacetime) = 1 →
      ∀ f g : Test n, VanishesAtCoincidence f →
        (∀ x, g x = f (assemble fun i => R (point x i))) → S n g = S n f
  reflection_invariant : ∀ (n : ℕ) (f : Test n), VanishesAtCoincidence f →
    S n (timeReflect f) = S n f
  permutation_invariant : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Test n),
    VanishesAtCoincidence f → S n (permute σ f) = S n f
  reflection_positive : ∀ (N : ℕ) (f : (n : ℕ) → Test n) (h : (j k : ℕ) → Test (j + k)),
    (∀ n, PositiveTimeOrdered (f n)) → (∀ j k, IsReflectedProduct (f j) (f k) (h j k)) →
      0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S (j + k) (h j k)
  cluster : ∀ (j k : ℕ) (f : Test j) (g : Test k) (a : Spacetime) (h : ℝ → Test (j + k)),
    PositiveTimeOrdered f → PositiveTimeOrdered g → time a = 0 → a ≠ 0 →
      (∀ t, IsReflectedProduct f (blockTranslate (t • a) g) (h t)) →
        Tendsto (fun t => S (j + k) (h t)) atTop (𝓝 (S j f * S k g))

def HasExponentialClustering (S : Hierarchy) (Δ : ℝ) : Prop :=
  ∀ (j k : ℕ) (f : Test j) (g : Test k), PositiveTimeOrdered f → PositiveTimeOrdered g →
    ∃ C : ℝ, ∀ (t : ℝ) (h : Test (j + k)), 0 ≤ t →
      IsReflectedProduct f (blockTranslate (timeSpacetime t) g) h →
        |S (j + k) h - S j f * S k g| ≤ C * Real.exp (-(Δ * t))

def HasConnectedTwoPoint (S : Hierarchy) : Prop :=
  ∃ (f : Test 1) (h : Test (1 + 1)), HasCompactSupport f ∧
    (∀ x ∈ tsupport f, 0 < time (point x 0)) ∧ IsReflectedProduct f f h ∧
      S (1 + 1) h ≠ S 1 f * S 1 f

def orderedTube (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  {z | ∀ i j : Fin n, i < j → 0 < (z j 0 - z i 0).im ∧
    lorentzInner (fun μ => (z j μ - z i μ).im) (fun μ => (z j μ - z i μ).im) < 0}

def tubeApproach (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 4)) : Fin n → Fin 4 → ℂ :=
  fun i μ => (WithLp.equiv 2 (Fin 4 → ℝ) (x i) μ : ℂ) +
    if μ = 0 then ((((i : ℕ) : ℝ) * ε : ℝ) : ℂ) * Complex.I else 0

def imaginaryTime (x : Configuration n) : Fin n → Fin 4 → ℂ :=
  fun i μ => if μ = 0 then (time (point x i) : ℂ) * Complex.I
    else (WithLp.equiv 2 (Fin 4 → ℝ) (point x i) μ : ℂ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure IsWightmanContinuation (qft : WightmanTheory Unit H) (S : Hierarchy) (n : ℕ)
    (F : (Fin n → Fin 4 → ℂ) → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (orderedTube n)
  boundary_value : ∀ f : Fin n → PhysProof.SchwartzSpace4,
    Tendsto (fun ε : ℝ => ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
      F (tubeApproach ε x) * ∏ i, ((f i (x i) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (smearedWightmanFunction qft (List.ofFn fun i => ((), f i))))
  euclidean_value : ∀ f : Test n, TimeOrdered f →
    ((S n f : ℝ) : ℂ) = ∫ x : Configuration n, F (imaginaryTime x) * ((f x : ℝ) : ℂ)

def SchwingerTie (S : Hierarchy) (qft : WightmanTheory Unit H) : Prop :=
  ∀ n : ℕ, ∃ F : (Fin n → Fin 4 → ℂ) → ℂ, IsWightmanContinuation qft S n F

def HasReconstructedTheory (S : Hierarchy) (Δ : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (qft : WightmanTheory Unit H), Nonempty (HermitianCyclicFields qft) ∧
      qft.isNontrivial ∧ qft.hasMassGap Δ ∧ SchwingerTie S qft

theorem imaginaryTime_mem_orderedTube {x : Configuration n}
    (hx : ∀ i j : Fin n, i < j → time (point x i) < time (point x j)) :
    imaginaryTime x ∈ orderedTube n := by
  intro i j hij
  have h0 : (imaginaryTime x j 0 - imaginaryTime x i 0).im =
      time (point x j) - time (point x i) := by
    simp [imaginaryTime]
  have h1 : ∀ μ : Fin 4, μ ≠ 0 → (imaginaryTime x j μ - imaginaryTime x i μ).im = 0 := by
    intro μ hμ
    simp [imaginaryTime, hμ]
  have hpos : 0 < time (point x j) - time (point x i) := sub_pos.mpr (hx i j hij)
  refine ⟨hpos.trans_eq h0.symm, ?_⟩
  rw [lorentzInner_apply, h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
  nlinarith [mul_pos hpos hpos]

end statement

assert_pure_kernel point_assemble
assert_pure_kernel assemble_point
assert_pure_kernel point_firstPoints
assert_pure_kernel point_lastPoints
assert_pure_kernel norm_sq_eq_first_add_last
assert_pure_kernel exists_reflectedProduct
assert_pure_kernel IsReflectedProduct.unique
assert_pure_kernel time_point_timeReflectConfig
assert_pure_kernel tsupport_reflectedProduct_subset
assert_pure_kernel hasCompactSupport_reflectedProduct
assert_pure_kernel positiveTimeOrdered_of_tsupport
assert_pure_kernel abs_apply_le_schwartzSize
assert_pure_kernel imaginaryTime_mem_orderedTube

end PhysProof.OSSchwartz
