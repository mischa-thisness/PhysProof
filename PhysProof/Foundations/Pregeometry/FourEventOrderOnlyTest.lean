import PhysProof.Foundations.Pregeometry.FourEventDiamondTest

/-! Order-only four-event test in two dimensions — Characterizes uniform copulas and atomless-marginal product laws via undirected comparability sum of squares, six-pattern, conformal-factor, and two-valued Hoeffding bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set PhysProof.Pregeometry.FourEventDiamondTest
open scoped unitInterval ENNReal ContDiff Classical

namespace PhysProof.Pregeometry.FourEventOrderOnlyTest

def unitSquareUniform : Measure (I × I) :=
  (volume : Measure (I × I))

def causalComparable {α : Type*} [LE α] (a b : α × α) : Prop :=
  (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)

def compSign {α : Type*} [LE α] (a b : α × α) : ℝ :=
  if causalComparable a b then 1 else -1

def orderCycleScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  compSign (v 0) (v 1) * compSign (v 1) (v 2) * compSign (v 2) (v 3) * compSign (v 3) (v 0) -
    1 / 9

def orderOnlyFourEventStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ v, orderCycleScore v ∂(Measure.pi fun _ : Fin 4 => μ)

def compDegree {α : Type*} [LE α] (v : Fin 4 → α × α) (i : Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 => j ≠ i ∧ causalComparable (v i) (v j)).card

def uniformCompDegreeParity {α : Type*} [LE α] (v : Fin 4 → α × α) : Prop :=
  ∀ i j : Fin 4, compDegree v i % 2 = compDegree v j % 2

def orderOnlyTwoValuedScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  if uniformCompDegreeParity v then 1 / 18 else -1 / 36

def orderOnlyTwoValuedStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ v, orderOnlyTwoValuedScore v ∂(Measure.pi fun _ : Fin 4 => μ)

def orderOnlyTwoValuedEmpirical {α : Type*} [LE α] (m : ℕ) (s : Fin (4 * m) → α × α) : ℝ :=
  (∑ k : Fin m, orderOnlyTwoValuedScore (groupSlice k s)) / (m : ℝ)

def fourEventSymmScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  (∑ e : Equiv.Perm (Fin 4), fourEventScore (v ∘ e)) / 24

def fourEventSymmEmpirical {α : Type*} [LE α] (m : ℕ) (s : Fin (4 * m) → α × α) : ℝ :=
  (∑ k : Fin m, fourEventSymmScore (groupSlice k s)) / (m : ℝ)

def copulaDiscrepancy (μ : Measure (I × I)) (p : I × I) : ℝ :=
  jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)

def centeredCopulaDiscrepancy (μ : Measure (I × I)) (p : I × I) : ℝ :=
  copulaDiscrepancy μ p -
    (∫ v : I, copulaDiscrepancy μ (p.1, v) ∂(volume : Measure I)) -
    (∫ u : I, copulaDiscrepancy μ (u, p.2) ∂(volume : Measure I)) +
    (∫ q : I × I, copulaDiscrepancy μ q ∂unitSquareUniform)

def kendallTau {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ p, compSign p.1 p.2 ∂(μ.prod μ)

def patternChain3 {α : Type*} [LE α] : Set (Fin 3 → α × α) :=
  {v | causalComparable (v 0) (v 1) ∧ causalComparable (v 1) (v 2) ∧
    causalComparable (v 0) (v 2)}

def patternAntichain3 {α : Type*} [LE α] : Set (Fin 3 → α × α) :=
  {v | ¬ causalComparable (v 0) (v 1) ∧ ¬ causalComparable (v 1) (v 2) ∧
    ¬ causalComparable (v 0) (v 2)}

def pattern2143 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | ∀ i : Fin 4, compDegree v i = 2}

def pattern3412 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | ∀ i : Fin 4, compDegree v i = 1}

def patternFence4 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | (Finset.univ.filter fun i : Fin 4 => compDegree v i = 1).card = 2 ∧
    (Finset.univ.filter fun i : Fin 4 => compDegree v i = 2).card = 2}

def sixPatternStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  (Measure.pi fun _ : Fin 3 => μ).real patternChain3 +
    (Measure.pi fun _ : Fin 3 => μ).real patternAntichain3 +
    (Measure.pi fun _ : Fin 4 => μ).real pattern2143 +
    (Measure.pi fun _ : Fin 4 => μ).real pattern3412 +
    (1 / 2 : ℝ) * (Measure.pi fun _ : Fin 4 => μ).real patternFence4

def conformalGaussCurvature (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 / Ω p) * nullLogMixedDeriv Ω p

def uniform01Real : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

def lineAtomicProductMeasure : Measure (ℝ × ℝ) :=
  (Measure.dirac (0 : ℝ)).prod uniform01Real

private theorem isProb_of_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {ν : Measure α} [IsProbabilityMeasure ν]
    (hX : μ.map Prod.fst = ν) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure α => m Set.univ) hX
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

private theorem isProb_of_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {ν : Measure β} [IsProbabilityMeasure ν]
    (hY : μ.map Prod.snd = ν) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure β => m Set.univ) hY
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

private theorem isProb_unitSquareUniform : IsProbabilityMeasure unitSquareUniform := by
  unfold unitSquareUniform
  infer_instance

private theorem int_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private theorem int_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private theorem int_mul' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (c : ℝ)
    (hf : Integrable f μ) :
    Integrable (fun x => c * f x) μ := hf.const_mul c

private theorem measurableSet_le_fun' {α δ : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace δ]
    {f g : δ → α} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : δ | f x ≤ g x} :=
  (hf.prodMk hg) OrderClosedTopology.isClosed_le'.measurableSet

private theorem measurableSet_causalComparable {α δ : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace δ]
    {f g : δ → α × α} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : δ | causalComparable (f x) (g x)} := by
  have h1 := measurableSet_le_fun' (measurable_fst.comp hf) (measurable_fst.comp hg)
  have h2 := measurableSet_le_fun' (measurable_snd.comp hf) (measurable_snd.comp hg)
  have h3 := measurableSet_le_fun' (measurable_fst.comp hg) (measurable_fst.comp hf)
  have h4 := measurableSet_le_fun' (measurable_snd.comp hg) (measurable_snd.comp hf)
  exact (h1.inter h2).union (h3.inter h4)

private theorem measurable_compSign_comp {α δ : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace δ]
    {f g : δ → α × α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : δ => compSign (f x) (g x)) :=
  Measurable.ite (measurableSet_causalComparable hf hg) measurable_const measurable_const

private theorem causalComparable_symm {α : Type*} [LE α] (a b : α × α) :
    causalComparable a b ↔ causalComparable b a := by
  unfold causalComparable
  tauto

private theorem compSign_symm {α : Type*} [LE α] (a b : α × α) :
    compSign a b = compSign b a := by
  unfold compSign
  simp only [causalComparable_symm a b]

private theorem abs_compSign {α : Type*} [LE α] (a b : α × α) :
    |compSign a b| = 1 := by
  unfold compSign
  split_ifs <;> norm_num

private theorem measurable_orderCycleScore {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    Measurable (orderCycleScore (α := α)) := by
  unfold orderCycleScore
  have hpi : ∀ i : Fin 4, Measurable (fun v : Fin 4 → α × α => v i) := fun i =>
    measurable_pi_apply i
  have h01 := measurable_compSign_comp (hpi 0) (hpi 1)
  have h12 := measurable_compSign_comp (hpi 1) (hpi 2)
  have h23 := measurable_compSign_comp (hpi 2) (hpi 3)
  have h30 := measurable_compSign_comp (hpi 3) (hpi 0)
  exact (((h01.mul h12).mul h23).mul h30).sub measurable_const

private theorem abs_orderCycleScore_le {α : Type*} [LE α] (v : Fin 4 → α × α) :
    |orderCycleScore v| ≤ 2 := by
  unfold orderCycleScore
  have hprod : |compSign (v 0) (v 1) * compSign (v 1) (v 2) *
      compSign (v 2) (v 3) * compSign (v 3) (v 0)| = 1 := by
    simp only [abs_mul, abs_compSign, mul_one]
  have htri := abs_sub_le
    (compSign (v 0) (v 1) * compSign (v 1) (v 2) * compSign (v 2) (v 3) * compSign (v 3) (v 0))
    0 (1 / 9)
  rw [sub_zero, zero_sub, abs_neg, hprod] at htri
  norm_num at htri
  linarith

private theorem measurable_compDegree {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (i : Fin 4) :
    Measurable (fun v : Fin 4 → α × α => compDegree v i) := by
  have heq : (fun v : Fin 4 → α × α => compDegree v i) =
      fun v => ∑ j : Fin 4, if j ≠ i ∧ causalComparable (v i) (v j) then (1 : ℕ) else 0 := by
    funext v
    rw [compDegree, Finset.card_filter]
  rw [heq]
  have hpi : ∀ k : Fin 4, Measurable (fun v : Fin 4 → α × α => v k) := fun k =>
    measurable_pi_apply k
  refine Finset.measurable_fun_sum Finset.univ fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact measurable_const
  · simp only [hji, ne_eq, not_false_eq_true, true_and]
    exact Measurable.ite
      (measurableSet_causalComparable (hpi i) (hpi j))
      measurable_const measurable_const

private theorem measurableSet_uniformCompDegreeParity {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet {v : Fin 4 → α × α | uniformCompDegreeParity v} := by
  have heq : {v : Fin 4 → α × α | uniformCompDegreeParity v} =
      ⋂ i : Fin 4, ⋂ j : Fin 4, {v : Fin 4 → α × α | compDegree v i % 2 = compDegree v j % 2} := by
    ext v
    simp [uniformCompDegreeParity]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact measurableSet_eq_fun
    ((measurable_from_top (f := fun n : ℕ => n % 2)).comp (measurable_compDegree i))
    ((measurable_from_top (f := fun n : ℕ => n % 2)).comp (measurable_compDegree j))

private theorem measurable_orderOnlyTwoValuedScore {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    Measurable (orderOnlyTwoValuedScore (α := α)) :=
  Measurable.ite measurableSet_uniformCompDegreeParity measurable_const measurable_const

private theorem measurePreserving_perm_pi {β : Type*} [MeasurableSpace β]
    {n : ℕ} (μ : Measure β) [IsProbabilityMeasure μ] (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun v : Fin n → β => v ∘ e)
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun v : Fin n → β => v ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun v : Fin n → β => v ∘ e) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin n => s (e.symm j)) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      simpa only [Equiv.apply_symm_apply] using h (e.symm j)
    · intro h i
      simpa only [Equiv.symm_apply_apply] using h (e i)
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e.symm (fun j => μ (s (e.symm j))) (fun i => μ (s i)) fun _ => rfl

private def perm4Tuples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private def distinct4Set : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  perm4Tuples.toFinset

private theorem perm4Tuples_nodup : perm4Tuples.Nodup := by
  decide

private theorem mem_distinct4Set_iff (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    t ∈ distinct4Set ↔
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
  rcases t with ⟨a, b, c, d⟩
  rw [distinct4Set, List.mem_toFinset]
  fin_cases a <;> fin_cases b <;> revert c d <;> decide

private theorem sum_perm4_eq {M : Type*} [AddCommMonoid M]
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    (∑ e : Equiv.Perm (Fin 4), F (e 0) (e 1) (e 2) (e 3)) =
      (perm4Tuples.map fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2).sum := by
  have h1 : (∑ e : Equiv.Perm (Fin 4), F (e 0) (e 1) (e 2) (e 3)) =
      ∑ t ∈ distinct4Set, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    refine Finset.sum_nbij (fun e : Equiv.Perm (Fin 4) => (e 0, e 1, e 2, e 3)) ?_ ?_ ?_ ?_
    · intro e _
      rw [mem_distinct4Set_iff]
      refine ⟨e.injective.ne (by decide), e.injective.ne (by decide),
        e.injective.ne (by decide), e.injective.ne (by decide),
        e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · intro e1 _ e2 _ h
      have h0 : e1 0 = e2 0 := congrArg Prod.fst h
      have h1 : e1 1 = e2 1 := congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.1) h
      have h2 : e1 2 = e2 2 := congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.1) h
      have h3 : e1 3 = e2 3 := congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.2) h
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · intro t ht
      simp only [Finset.mem_coe] at ht
      rw [mem_distinct4Set_iff] at ht
      let f : Fin 4 → Fin 4 := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val] at hij
        · rfl
        · exact (ht.1 hij).elim
        · exact (ht.2.1 hij).elim
        · exact (ht.2.2.1 hij).elim
        · exact (ht.1 hij.symm).elim
        · rfl
        · exact (ht.2.2.2.1 hij).elim
        · exact (ht.2.2.2.2.1 hij).elim
        · exact (ht.2.1 hij.symm).elim
        · exact (ht.2.2.2.1 hij.symm).elim
        · rfl
        · exact (ht.2.2.2.2.2 hij).elim
        · exact (ht.2.2.1 hij.symm).elim
        · exact (ht.2.2.2.2.1 hij.symm).elim
        · exact (ht.2.2.2.2.2 hij.symm).elim
        · rfl
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj),
        Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [h1, distinct4Set, List.sum_toFinset _ perm4Tuples_nodup]

private def graphAdj (b01 b02 b03 b12 b13 b23 : Bool) : Fin 4 → Fin 4 → Bool
  | 0, 1 | 1, 0 => b01
  | 0, 2 | 2, 0 => b02
  | 0, 3 | 3, 0 => b03
  | 1, 2 | 2, 1 => b12
  | 1, 3 | 3, 1 => b13
  | 2, 3 | 3, 2 => b23
  | _, _ => true

private def graphSignInt (g : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : ℤ :=
  if g i j then 1 else -1

private def graphDegNat (g : Fin 4 → Fin 4 → Bool) (i : Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 => j ≠ i ∧ g i j = true).card

private def graphParityBool (g : Fin 4 → Fin 4 → Bool) : Bool :=
  decide (∀ i j : Fin 4, graphDegNat g i % 2 = graphDegNat g j % 2)

private theorem graph_cycle_sum_int (b01 b02 b03 b12 b13 b23 : Bool) :
    let g := graphAdj b01 b02 b03 b12 b13 b23
    (perm4Tuples.map fun t =>
      graphSignInt g t.1 t.2.1 * graphSignInt g t.2.1 t.2.2.1 *
      graphSignInt g t.2.2.1 t.2.2.2 * graphSignInt g t.2.2.2 t.1).sum =
    if graphParityBool g then 24 else -8 := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> decide

private theorem sum_orderCycleScore_perm4 {α : Type*} [LE α] (v : Fin 4 → α × α) :
    (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) / 24 =
      16 * orderOnlyTwoValuedScore v := by
  let b01 := decide (causalComparable (v 0) (v 1))
  let b02 := decide (causalComparable (v 0) (v 2))
  let b03 := decide (causalComparable (v 0) (v 3))
  let b12 := decide (causalComparable (v 1) (v 2))
  let b13 := decide (causalComparable (v 1) (v 3))
  let b23 := decide (causalComparable (v 2) (v 3))
  let g := graphAdj b01 b02 b03 b12 b13 b23
  have hgad : ∀ i j : Fin 4, i ≠ j → g i j = decide (causalComparable (v i) (v j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | rfl
      | exact decide_eq_decide.2 (causalComparable_symm _ _)
  have hsign : ∀ i j : Fin 4, i ≠ j → compSign (v i) (v j) = (graphSignInt g i j : ℝ) := by
    intro i j hij
    unfold compSign graphSignInt
    rw [hgad i j hij]
    by_cases h : causalComparable (v i) (v j) <;> simp [h]
  have hdeg : ∀ i : Fin 4, compDegree v i = graphDegNat g i := by
    intro i
    unfold compDegree graphDegNat
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hji, hc⟩
      exact ⟨hji, by rw [hgad i j hji.symm]; exact decide_eq_true hc⟩
    · rintro ⟨hji, hg⟩
      rw [hgad i j hji.symm, decide_eq_true_iff] at hg
      exact ⟨hji, hg⟩
  have hpar : uniformCompDegreeParity v ↔ graphParityBool g = true := by
    simp only [uniformCompDegreeParity, graphParityBool, decide_eq_true_eq, hdeg]
  have hsum_split :
      (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) =
        (∑ e : Equiv.Perm (Fin 4),
          compSign (v (e 0)) (v (e 1)) * compSign (v (e 1)) (v (e 2)) *
          compSign (v (e 2)) (v (e 3)) * compSign (v (e 3)) (v (e 0))) -
        24 * (1 / 9 : ℝ) := by
    unfold orderCycleScore
    simp only [Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.factorial, nsmul_eq_mul]
    norm_num
  rw [hsum_split, sum_perm4_eq (F := fun a b c d =>
    compSign (v a) (v b) * compSign (v b) (v c) * compSign (v c) (v d) * compSign (v d) (v a))]
  have hmap_eq : (perm4Tuples.map fun t =>
        compSign (v t.1) (v t.2.1) * compSign (v t.2.1) (v t.2.2.1) *
        compSign (v t.2.2.1) (v t.2.2.2) * compSign (v t.2.2.2) (v t.1)) =
      (perm4Tuples.map fun t =>
        ((graphSignInt g t.1 t.2.1 * graphSignInt g t.2.1 t.2.2.1 *
          graphSignInt g t.2.2.1 t.2.2.2 * graphSignInt g t.2.2.2 t.1 : ℤ) : ℝ)) := by
    refine List.map_congr_left fun t ht => ?_
    have hmem : t ∈ distinct4Set := List.mem_toFinset.2 ht
    rw [mem_distinct4Set_iff] at hmem
    rw [hsign t.1 t.2.1 hmem.1, hsign t.2.1 t.2.2.1 hmem.2.2.2.1,
      hsign t.2.2.1 t.2.2.2 hmem.2.2.2.2.2, hsign t.2.2.2 t.1 hmem.2.2.1.symm]
    push_cast
    rfl
  rw [hmap_eq]
  have hcast_sum : (perm4Tuples.map fun t =>
        ((graphSignInt g t.1 t.2.1 * graphSignInt g t.2.1 t.2.2.1 *
          graphSignInt g t.2.2.1 t.2.2.2 * graphSignInt g t.2.2.2 t.1 : ℤ) : ℝ)).sum =
      (((perm4Tuples.map fun t =>
        graphSignInt g t.1 t.2.1 * graphSignInt g t.2.1 t.2.2.1 *
        graphSignInt g t.2.2.1 t.2.2.2 * graphSignInt g t.2.2.2 t.1).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hcast_sum, graph_cycle_sum_int b01 b02 b03 b12 b13 b23]
  unfold orderOnlyTwoValuedScore
  by_cases hp : graphParityBool g = true
  · have hup : uniformCompDegreeParity v := hpar.2 hp
    have hp' : graphParityBool (graphAdj b01 b02 b03 b12 b13 b23) = true := hp
    simp only [hp', ↓reduceIte, hup]
    norm_num
  · have hup : ¬ uniformCompDegreeParity v := fun h => hp (hpar.1 h)
    have hpf : graphParityBool (graphAdj b01 b02 b03 b12 b13 b23) = false := Bool.eq_false_iff.2 hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, hup]
    norm_num

private theorem orderOnlyFourEventStat_eq_sixteen_mul_twoValued {α : Type*}
    [Preorder α] [TopologicalSpace α] [SecondCountableTopology α]
    [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure (α × α)) [IsProbabilityMeasure μ] :
    orderOnlyFourEventStat μ = 16 * orderOnlyTwoValuedStat μ := by
  let P4 := Measure.pi fun _ : Fin 4 => μ
  have hint_e : ∀ e : Equiv.Perm (Fin 4),
      Integrable (fun v : Fin 4 → α × α => orderCycleScore (v ∘ e)) P4 := by
    intro e
    have hmp := measurePreserving_perm_pi μ e
    refine Integrable.of_bound
      (measurable_orderCycleScore.comp hmp.measurable).aestronglyMeasurable 2
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs]
    exact abs_orderCycleScore_le (v ∘ e)
  have heq_e : ∀ e : Equiv.Perm (Fin 4),
      (∫ v, orderCycleScore (v ∘ e) ∂P4) = orderOnlyFourEventStat μ := by
    intro e
    have hmp := measurePreserving_perm_pi μ e
    have h := integral_map (μ := P4) (φ := fun v => v ∘ e)
      hmp.measurable.aemeasurable measurable_orderCycleScore.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  have havg : (∫ v, (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) / 24 ∂P4) =
      orderOnlyFourEventStat μ := by
    rw [integral_div, integral_finsetSum _ fun e _ => hint_e e]
    simp only [heq_e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial, nsmul_eq_mul]
    norm_num
  rw [← havg]
  simp_rw [sum_orderCycleScore_perm4]
  rw [integral_const_mul]
  rfl

private def bernK1 (x u : ℝ) : ℝ :=
  x - (if u ≤ x then (1 : ℝ) else 0) + (1 / 2 - u)

private def bernB2 (s : ℝ) : ℝ :=
  s ^ 2 - s + 1 / 6

private def sgnLt (a b : ℝ) : ℝ :=
  if a < b then 1 else -1

private theorem measurable_bernK1 : Measurable (fun p : ℝ × ℝ => bernK1 p.1 p.2) := by
  unfold bernK1
  refine (measurable_fst.sub ?_).add (measurable_const.sub measurable_snd)
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const

private theorem continuous_bernB2 : Continuous bernB2 := by
  unfold bernB2
  fun_prop

private theorem measurable_bernK1_I {δ : Type*} [MeasurableSpace δ]
    {f g : δ → I} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : δ => bernK1 (f x : ℝ) (g x : ℝ)) :=
  measurable_bernK1.comp ((measurable_subtypeVal.comp hf).prodMk (measurable_subtypeVal.comp hg))

private theorem measurable_bernB2_I {δ : Type*} [MeasurableSpace δ]
    {f g : δ → I} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : δ => bernB2 |(f x : ℝ) - (g x : ℝ)|) :=
  continuous_bernB2.measurable.comp
    (continuous_abs.measurable.comp
      ((measurable_subtypeVal.comp hf).sub (measurable_subtypeVal.comp hg)))

private theorem abs_bernK1_le {x u : I} : |bernK1 (x : ℝ) (u : ℝ)| ≤ 1 := by
  unfold bernK1
  have hx0 := x.property.1
  have hx1 := x.property.2
  have hu0 := u.property.1
  have hu1 := u.property.2
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

private theorem abs_bernB2_le {x u : I} : abs (bernB2 |(x : ℝ) - (u : ℝ)|) ≤ 1 := by
  unfold bernB2
  have hx0 := x.property.1
  have hx1 := x.property.2
  have hu0 := u.property.1
  have hu1 := u.property.2
  have habs0 : 0 ≤ |(x : ℝ) - (u : ℝ)| := abs_nonneg _
  have habs1 : |(x : ℝ) - (u : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le]
  constructor <;> nlinarith

private theorem bernK1_antisymm {x u : ℝ} (h : x ≠ u) : bernK1 x u = -bernK1 u x := by
  unfold bernK1
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : ¬ u ≤ x := not_le.2 hlt
    have h2 : x ≤ u := hlt.le
    simp only [h1, h2, ↓reduceIte]
    ring
  · have h1 : u ≤ x := hgt.le
    have h2 : ¬ x ≤ u := not_le.2 hgt
    simp only [h1, h2, ↓reduceIte]
    ring

private theorem bernK1_sq_eq {x u : ℝ} (h : x ≠ u) :
    bernK1 x u ^ 2 = bernB2 |x - u| + 1 / 12 := by
  unfold bernK1 bernB2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : ¬ u ≤ x := not_le.2 hlt
    simp only [h1, ↓reduceIte, abs_of_neg (sub_neg.2 hlt)]
    ring
  · have h1 : u ≤ x := hgt.le
    simp only [h1, ↓reduceIte, abs_of_pos (sub_pos.2 hgt)]
    ring

private theorem bern_id1a (t : ℝ) : (1 - 2 * t) ^ 2 = 1 / 3 + 4 * bernB2 t := by
  unfold bernB2
  ring

private theorem bern_id1b {x1 x2 : ℝ} (h : x1 ≠ x2) :
    (1 - 2 * |x1 - x2|) * sgnLt x1 x2 = 2 * bernK1 x1 x2 := by
  unfold sgnLt bernK1
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : ¬ x2 ≤ x1 := not_le.2 hlt
    simp only [hlt, h1, ↓reduceIte, abs_of_neg (sub_neg.2 hlt)]
    ring
  · have h1 : ¬ x1 < x2 := not_lt.2 hgt.le
    have h2 : x2 ≤ x1 := hgt.le
    simp only [h1, h2, ↓reduceIte, abs_of_pos (sub_pos.2 hgt)]
    ring

private theorem bern_id1d {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    bernK1 a b * bernK1 b c + bernK1 b c * bernK1 c a + bernK1 c a * bernK1 a b =
      -(1 / 2) * (bernB2 |a - b| + bernB2 |b - c| + bernB2 |c - a|) := by
  have hsum_sq : (bernK1 a b + bernK1 b c + bernK1 c a) ^ 2 = 1 / 4 := by
    unfold bernK1
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hca with h3 | h3
    · linarith
    · simp only [not_le.2 h1, not_le.2 h2, h3.le, ↓reduceIte]; ring
    · simp only [not_le.2 h1, h2.le, not_le.2 h3, ↓reduceIte]; ring
    · simp only [not_le.2 h1, h2.le, h3.le, ↓reduceIte]; ring
    · simp only [h1.le, not_le.2 h2, not_le.2 h3, ↓reduceIte]; ring
    · simp only [h1.le, not_le.2 h2, h3.le, ↓reduceIte]; ring
    · simp only [h1.le, h2.le, not_le.2 h3, ↓reduceIte]; ring
    · linarith
  have hsq1 := bernK1_sq_eq hab
  have hsq2 := bernK1_sq_eq hbc
  have hsq3 := bernK1_sq_eq hca
  linarith

private theorem sgnLt_mul_eq {x1 x2 x : ℝ} (h12 : x1 ≠ x2) (h1 : x ≠ x1) (h2 : x ≠ x2) :
    sgnLt x1 x * sgnLt x x2 =
      (2 * |x1 - x2| - 1) + 2 * sgnLt x1 x2 * (bernK1 x1 x - bernK1 x2 x) := by
  unfold sgnLt bernK1
  rcases lt_or_gt_of_ne h12 with h12lt | h12gt
  · rw [abs_of_neg (sub_neg.2 h12lt)]
    rcases lt_or_gt_of_ne h1 with hx1 | hx1
    · have hx2 : x < x2 := hx1.trans h12lt
      simp only [h12lt, not_lt.2 hx1.le, hx2, hx1.le, hx2.le, ↓reduceIte]
      ring
    · rcases lt_or_gt_of_ne h2 with hx2 | hx2
      · simp only [h12lt, hx1, hx2, not_le.2 hx1, hx2.le, ↓reduceIte]
        ring
      · simp only [h12lt, hx1, not_lt.2 hx2.le, not_le.2 hx1, not_le.2 hx2, ↓reduceIte]
        ring
  · rw [abs_of_pos (sub_pos.2 h12gt)]
    rcases lt_or_gt_of_ne h2 with hx2 | hx2
    · have hx1 : x < x1 := hx2.trans h12gt
      simp only [not_lt.2 h12gt.le, not_lt.2 hx1.le, hx2, hx1.le, hx2.le, ↓reduceIte]
      ring
    · rcases lt_or_gt_of_ne h1 with hx1 | hx1
      · simp only [not_lt.2 h12gt.le, not_lt.2 hx1.le, not_lt.2 hx2.le, hx1.le, not_le.2 hx2,
          ↓reduceIte]
        ring
      · simp only [not_lt.2 h12gt.le, hx1, not_lt.2 hx2.le, not_le.2 hx1, not_le.2 hx2, ↓reduceIte]
        ring

private theorem compSign_eq_sgnLt_mul {a b : I × I} (hx : a.1 ≠ b.1) (hy : a.2 ≠ b.2) :
    compSign a b = sgnLt (a.1 : ℝ) (b.1 : ℝ) * sgnLt (a.2 : ℝ) (b.2 : ℝ) := by
  have hx' : (a.1 : ℝ) ≠ (b.1 : ℝ) := fun h => hx (Subtype.ext h)
  have hy' : (a.2 : ℝ) ≠ (b.2 : ℝ) := fun h => hy (Subtype.ext h)
  unfold compSign causalComparable sgnLt
  rcases lt_or_gt_of_ne hx' with hxl | hxr <;> rcases lt_or_gt_of_ne hy' with hyl | hyr
  · have h1 : a.1 ≤ b.1 := hxl.le
    have h2 : a.2 ≤ b.2 := hyl.le
    simp only [h1, h2, and_self, true_or, hxl, hyl, ↓reduceIte, mul_one]
  · have h1 : ¬ a.2 ≤ b.2 := not_le.2 hyr
    have h2 : ¬ b.1 ≤ a.1 := not_le.2 hxl
    simp only [h1, h2, and_false, false_and, or_self, hxl, not_lt.2 hyr.le, ↓reduceIte]
    norm_num
  · have h1 : ¬ a.1 ≤ b.1 := not_le.2 hxr
    have h2 : ¬ b.2 ≤ a.2 := not_le.2 hyl
    simp only [h1, h2, and_false, false_and, or_self, not_lt.2 hxr.le, hyl, ↓reduceIte]
    norm_num
  · have h1 : b.1 ≤ a.1 := hxr.le
    have h2 : b.2 ≤ a.2 := hyr.le
    simp only [h1, h2, and_self, or_true, not_lt.2 hxr.le, not_lt.2 hyr.le, ↓reduceIte]
    norm_num

private theorem integral_unitInterval_pow' (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n ∂(volume : Measure I)) = 1 / ((n : ℝ) + 1) := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc (fun x : ℝ => x ^ n),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

private theorem integral_unitInterval_id' :
    (∫ x : I, (x : ℝ) ∂(volume : Measure I)) = 1 / 2 := by
  have h := integral_unitInterval_pow' 1
  simp only [pow_one, Nat.cast_one] at h
  linarith

private theorem integral_unitInterval_sq' :
    (∫ x : I, (x : ℝ) ^ 2 ∂(volume : Measure I)) = 1 / 3 := by
  have h := integral_unitInterval_pow' 2
  norm_num at h
  exact h

private theorem unitInterval_volume_singleton (x : I) :
    (volume : Measure I) {x} = 0 := by
  rw [unitInterval.volume_apply, Set.image_singleton, Real.volume_singleton]

private theorem integral_unitInterval_Iic_one (x : I) :
    (∫ u : I, (if u ≤ x then (1 : ℝ) else 0) ∂(volume : Measure I)) = (x : ℝ) := by
  have heq : (fun u : I => if u ≤ x then (1 : ℝ) else 0) =
      (Set.Iic x).indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp [Set.indicator_apply]
  rw [heq, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal x.property.1]

private theorem integral_unitInterval_Ici_one (u : I) :
    (∫ x : I, (if u ≤ x then (1 : ℝ) else 0) ∂(volume : Measure I)) = 1 - (u : ℝ) := by
  have heq : (fun x : I => if u ≤ x then (1 : ℝ) else 0) =
      (Set.Ici u).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp [Set.indicator_apply]
  rw [heq, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
    measureReal_def, unitInterval.volume_Ici, ENNReal.toReal_ofReal (sub_nonneg.2 u.property.2)]

private theorem integral_unitInterval_Iic_val (x : I) :
    (∫ u : I, (if u ≤ x then (u : ℝ) else 0) ∂(volume : Measure I)) = (x : ℝ) ^ 2 / 2 := by
  have heq : (fun u : I => if u ≤ x then (u : ℝ) else 0) =
      fun u : I => (Set.Iic (x : ℝ)).indicator (fun y : ℝ => y) (u : ℝ) := by
    funext u
    simp only [Set.indicator_apply, Set.mem_Iic, Subtype.coe_le_coe]
  rw [heq, unitInterval.volume_def,
    integral_subtype_comap measurableSet_Icc ((Set.Iic (x : ℝ)).indicator (fun y : ℝ => y)),
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic (x : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (x : ℝ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨hyx, hy0, _⟩; exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩; exact ⟨hyx, hy0, hyx.trans x.property.2⟩
  rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le x.property.1, integral_id]
  ring

private theorem integral_bernK1_right (x : I) :
    (∫ u : I, bernK1 (x : ℝ) (u : ℝ) ∂(volume : Measure I)) = 0 := by
  have heq : (fun u : I => bernK1 (x : ℝ) (u : ℝ)) =
      fun u : I => ((x : ℝ) + 1 / 2) - (if u ≤ x then (1 : ℝ) else 0) - (u : ℝ) := by
    funext u
    simp only [bernK1, Subtype.coe_le_coe]
    ring
  rw [heq]
  have h1 : Integrable (fun _ : I => (x : ℝ) + 1 / 2) (volume : Measure I) := integrable_const _
  have h2 : Integrable (fun u : I => if u ≤ x then (1 : ℝ) else 0) (volume : Measure I) := by
    have : (fun u : I => if u ≤ x then (1 : ℝ) else 0) =
        (Set.Iic x).indicator (fun _ => (1 : ℝ)) := by
      funext u; simp [Set.indicator_apply]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h3 : Integrable (fun u : I => (u : ℝ)) (volume : Measure I) :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (int_sub' h1 h2) h3, integral_sub h1 h2, integral_const, probReal_univ,
    one_smul, integral_unitInterval_Iic_one x]
  rw [integral_unitInterval_id']
  ring

private theorem integral_bernK1_left (u : I) :
    (∫ x : I, bernK1 (x : ℝ) (u : ℝ) ∂(volume : Measure I)) = 0 := by
  have heq : (fun x : I => bernK1 (x : ℝ) (u : ℝ)) =
      fun x : I => (x : ℝ) - (if u ≤ x then (1 : ℝ) else 0) + (1 / 2 - (u : ℝ)) := by
    funext x
    simp only [bernK1, Subtype.coe_le_coe]
  rw [heq]
  have h1 : Integrable (fun x : I => (x : ℝ)) (volume : Measure I) :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : I => if u ≤ x then (1 : ℝ) else 0) (volume : Measure I) := by
    have : (fun x : I => if u ≤ x then (1 : ℝ) else 0) =
        (Set.Ici u).indicator (fun _ => (1 : ℝ)) := by
      funext x; simp [Set.indicator_apply]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have h3 : Integrable (fun _ : I => 1 / 2 - (u : ℝ)) (volume : Measure I) := integrable_const _
  rw [integral_add (int_sub' h1 h2) h3, integral_sub h1 h2, integral_const, probReal_univ,
    one_smul, integral_unitInterval_Ici_one u, integral_unitInterval_id']
  ring

private theorem bern_id1c (x1 x2 : I) :
    (∫ u : I, bernK1 (x1 : ℝ) (u : ℝ) * bernK1 (x2 : ℝ) (u : ℝ) ∂(volume : Measure I)) =
      (1 / 2 : ℝ) * bernB2 |(x1 : ℝ) - (x2 : ℝ)| := by
  let a : ℝ := (x1 : ℝ) + 1 / 2
  let b : ℝ := (x2 : ℝ) + 1 / 2
  have hexpand : (fun u : I => bernK1 (x1 : ℝ) (u : ℝ) * bernK1 (x2 : ℝ) (u : ℝ)) =
      fun u : I =>
        ((a * b - (a + b) * (u : ℝ) + (u : ℝ) ^ 2) -
          b * (if u ≤ x1 then (1 : ℝ) else 0) +
          (if u ≤ x1 then (u : ℝ) else 0) -
          a * (if u ≤ x2 then (1 : ℝ) else 0) +
          (if u ≤ x2 then (u : ℝ) else 0)) +
          (if u ≤ min x1 x2 then (1 : ℝ) else 0) := by
    funext u
    simp only [bernK1, a, b, Subtype.coe_le_coe, le_min_iff]
    by_cases h1 : u ≤ x1 <;> by_cases h2 : u ≤ x2 <;> simp [h1, h2] <;> ring
  rw [hexpand]
  have hi_c : Integrable (fun _ : I => a * b) (volume : Measure I) := integrable_const _
  have hi_1 : Integrable (fun u : I => (a + b) * (u : ℝ)) (volume : Measure I) :=
    (continuous_const.mul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_2 : Integrable (fun u : I => (u : ℝ) ^ 2) (volume : Measure I) :=
    (continuous_subtypeVal.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_poly : Integrable (fun u : I => a * b - (a + b) * (u : ℝ) + (u : ℝ) ^ 2)
      (volume : Measure I) := (hi_c.sub hi_1).add hi_2
  have hi_ind1 : Integrable (fun u : I => if u ≤ x1 then (1 : ℝ) else 0) (volume : Measure I) := by
    have : (fun u : I => if u ≤ x1 then (1 : ℝ) else 0) =
        (Set.Iic x1).indicator (fun _ => (1 : ℝ)) := by funext u; simp [Set.indicator_apply]
    rw [this]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hi_ind2 : Integrable (fun u : I => if u ≤ x2 then (1 : ℝ) else 0) (volume : Measure I) := by
    have : (fun u : I => if u ≤ x2 then (1 : ℝ) else 0) =
        (Set.Iic x2).indicator (fun _ => (1 : ℝ)) := by funext u; simp [Set.indicator_apply]
    rw [this]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hi_indm : Integrable (fun u : I => if u ≤ min x1 x2 then (1 : ℝ) else 0)
      (volume : Measure I) := by
    have : (fun u : I => if u ≤ min x1 x2 then (1 : ℝ) else 0) =
        (Set.Iic (min x1 x2)).indicator (fun _ => (1 : ℝ)) := by
      funext u; simp [Set.indicator_apply]
    rw [this]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hi_val1 : Integrable (fun u : I => if u ≤ x1 then (u : ℝ) else 0) (volume : Measure I) := by
    have : (fun u : I => if u ≤ x1 then (u : ℝ) else 0) =
        (Set.Iic x1).indicator (fun u : I => (u : ℝ)) := by funext u; simp [Set.indicator_apply]
    rw [this]
    exact (continuous_subtypeVal.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator measurableSet_Iic
  have hi_val2 : Integrable (fun u : I => if u ≤ x2 then (u : ℝ) else 0) (volume : Measure I) := by
    have : (fun u : I => if u ≤ x2 then (u : ℝ) else 0) =
        (Set.Iic x2).indicator (fun u : I => (u : ℝ)) := by funext u; simp [Set.indicator_apply]
    rw [this]
    exact (continuous_subtypeVal.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator measurableSet_Iic
  have hS1 := int_sub' hi_poly (int_mul' b hi_ind1)
  have hS2 := int_add' hS1 hi_val1
  have hS3 := int_sub' hS2 (int_mul' a hi_ind2)
  have hS4 := int_add' hS3 hi_val2
  rw [integral_add hS4 hi_indm, integral_add hS3 hi_val2, integral_sub hS2 (int_mul' a hi_ind2),
    integral_add hS1 hi_val1, integral_sub hi_poly (int_mul' b hi_ind1),
    integral_add (int_sub' hi_c hi_1) hi_2, integral_sub hi_c hi_1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_unitInterval_Iic_one x1, integral_unitInterval_Iic_one x2,
    integral_unitInterval_Iic_one (min x1 x2), integral_unitInterval_Iic_val x1,
    integral_unitInterval_Iic_val x2]
  rw [integral_unitInterval_id', integral_unitInterval_sq']
  change (a * b - (a + b) * (1 / 2) + 1 / 3 - b * (x1 : ℝ) + (x1 : ℝ) ^ 2 / 2 - a * (x2 : ℝ) +
    (x2 : ℝ) ^ 2 / 2) + min (x1 : ℝ) (x2 : ℝ) = (1 / 2) * bernB2 |(x1 : ℝ) - (x2 : ℝ)|
  unfold bernB2
  dsimp only [a, b]
  rcases le_total (x1 : ℝ) (x2 : ℝ) with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
    ring

private theorem bern_id1c_left (x1 x2 : I) :
    (∫ u : I, bernK1 (u : ℝ) (x1 : ℝ) * bernK1 (u : ℝ) (x2 : ℝ) ∂(volume : Measure I)) =
      (1 / 2 : ℝ) * bernB2 |(x1 : ℝ) - (x2 : ℝ)| := by
  rw [← bern_id1c x1 x2]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ u : I ∂(volume : Measure I), u ≠ x1 :=
    (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure I))).1 (unitInterval_volume_singleton x1)
  have h2 : ∀ᵐ u : I ∂(volume : Measure I), u ≠ x2 :=
    (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure I))).1 (unitInterval_volume_singleton x2)
  filter_upwards [h1, h2] with u hu1 hu2
  have hu1' : (x1 : ℝ) ≠ (u : ℝ) := fun h => hu1 (Subtype.ext h.symm)
  have hu2' : (x2 : ℝ) ≠ (u : ℝ) := fun h => hu2 (Subtype.ext h.symm)
  rw [bernK1_antisymm hu1', bernK1_antisymm hu2']
  ring

private theorem integral_bernB2_abs (y : I) :
    (∫ x : I, bernB2 |(x : ℝ) - (y : ℝ)| ∂(volume : Measure I)) = 0 := by
  have heq : (fun x : I => bernB2 |(x : ℝ) - (y : ℝ)|) =
      fun x : I => 2 * ∫ u : I, bernK1 (x : ℝ) (u : ℝ) * bernK1 (y : ℝ) (u : ℝ)
        ∂(volume : Measure I) := by
    funext x
    rw [bern_id1c x y]
    ring
  rw [heq, integral_const_mul]
  have hint : Integrable
      (Function.uncurry fun x u : I => bernK1 (x : ℝ) (u : ℝ) * bernK1 (y : ℝ) (u : ℝ))
      ((volume : Measure I).prod (volume : Measure I)) := by
    have hm : Measurable (fun p : I × I => bernK1 (p.1 : ℝ) (p.2 : ℝ) * bernK1 (y : ℝ) (p.2 : ℝ)) :=
      (measurable_bernK1_I measurable_fst measurable_snd).mul
        (measurable_bernK1_I measurable_const measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_bernK1_le (x := p.1) (u := p.2), abs_bernK1_le (x := y) (u := p.2),
      abs_nonneg (bernK1 (p.1 : ℝ) (p.2 : ℝ)), abs_nonneg (bernK1 (y : ℝ) (p.2 : ℝ))]
  rw [integral_integral_swap hint]
  have hinner : ∀ u : I,
      (∫ x : I, bernK1 (x : ℝ) (u : ℝ) * bernK1 (y : ℝ) (u : ℝ) ∂(volume : Measure I)) = 0 := by
    intro u
    rw [integral_mul_const, integral_bernK1_left u, zero_mul]
  simp_rw [hinner]
  simp

private theorem copula_singleton_fst_null (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I)) (c : I) :
    ∀ᵐ p : I × I ∂μ, p.1 ≠ c := by
  have h0 : μ {p : I × I | p.1 = c} = 0 := by
    have hpre : {p : I × I | p.1 = c} = Prod.fst ⁻¹' {c} := rfl
    rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton c), hX]
    exact unitInterval_volume_singleton c
  exact (measure_eq_zero_iff_ae_notMem (μ := μ) (s := {p : I × I | p.1 = c})).1 h0

private theorem copula_singleton_snd_null (μ : Measure (I × I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (c : I) :
    ∀ᵐ p : I × I ∂μ, p.2 ≠ c := by
  have h0 : μ {p : I × I | p.2 = c} = 0 := by
    have hpre : {p : I × I | p.2 = c} = Prod.snd ⁻¹' {c} := rfl
    rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton c), hY]
    exact unitInterval_volume_singleton c
  exact (measure_eq_zero_iff_ae_notMem (μ := μ) (s := {p : I × I | p.2 = c})).1 h0

private theorem copula_prod_no_ties_ae (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    ∀ᵐ pq : (I × I) × (I × I) ∂(μ.prod μ), pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2 := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have h1 : (μ.prod μ) {pq : (I × I) × (I × I) | pq.1.1 = pq.2.1} = 0 := by
    have hpre : {pq : (I × I) × (I × I) | pq.1.1 = pq.2.1} =
        Prod.map Prod.fst Prod.fst ⁻¹' {r : I × I | r.1 = r.2} := rfl
    have hdiag : MeasurableSet {r : I × I | r.1 = r.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hpre, ← Measure.map_apply (measurable_fst.prodMap measurable_fst) hdiag,
      ← Measure.map_prod_map μ μ measurable_fst measurable_fst, hX, ← Measure.volume_eq_prod]
    exact MyrheimMeyerTwoDimensional.coordinate_diagonal_null
  have h2 : (μ.prod μ) {pq : (I × I) × (I × I) | pq.1.2 = pq.2.2} = 0 := by
    have hpre : {pq : (I × I) × (I × I) | pq.1.2 = pq.2.2} =
        Prod.map Prod.snd Prod.snd ⁻¹' {r : I × I | r.1 = r.2} := rfl
    have hdiag : MeasurableSet {r : I × I | r.1 = r.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hpre, ← Measure.map_apply (measurable_snd.prodMap measurable_snd) hdiag,
      ← Measure.map_prod_map μ μ measurable_snd measurable_snd, hY, ← Measure.volume_eq_prod]
    exact MyrheimMeyerTwoDimensional.coordinate_diagonal_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1,
    measure_eq_zero_iff_ae_notMem.1 h2] with pq h1 h2
  exact ⟨h1, h2⟩

private theorem copula_map_cross_eq_vol (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (μ.prod μ).map (fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2)) = unitSquareUniform := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have h1 : (fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2)) = Prod.map Prod.fst Prod.snd := rfl
  rw [h1, ← Measure.map_prod_map μ μ measurable_fst measurable_snd, hX, hY,
    unitSquareUniform, Measure.volume_eq_prod]

private theorem copula_map_cross_swap_eq_vol (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (μ.prod μ).map (fun pq : (I × I) × (I × I) => (pq.2.1, pq.1.2)) = unitSquareUniform := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have h1 : (fun pq : (I × I) × (I × I) => (pq.2.1, pq.1.2)) =
      (fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2)) ∘ Prod.swap := rfl
  have hm : Measurable (fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2)) := by fun_prop
  rw [h1, ← Measure.map_map hm measurable_swap, Measure.prod_swap,
    copula_map_cross_eq_vol μ hX hY]

private theorem integral_copula_fst {μ : Measure (I × I)}
    (hX : μ.map Prod.fst = (volume : Measure I)) {f : I → ℝ} (hf : Measurable f) :
    (∫ q : I × I, f q.1 ∂μ) = ∫ x : I, f x ∂(volume : Measure I) := by
  have h := integral_map (μ := μ) (φ := Prod.fst) measurable_fst.aemeasurable
    hf.aestronglyMeasurable
  rw [hX] at h
  exact h.symm

private theorem integral_copula_snd {μ : Measure (I × I)}
    (hY : μ.map Prod.snd = (volume : Measure I)) {f : I → ℝ} (hf : Measurable f) :
    (∫ q : I × I, f q.2 ∂μ) = ∫ y : I, f y ∂(volume : Measure I) := by
  have h := integral_map (μ := μ) (φ := Prod.snd) measurable_snd.aemeasurable
    hf.aestronglyMeasurable
  rw [hY] at h
  exact h.symm

private theorem continuous_jointCDF' (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    Continuous (jointCDF μ) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have hfst : ∀ u₁ u₂ v : I, |jointCDF μ (u₁, v) - jointCDF μ (u₂, v)| ≤ |(u₁ : ℝ) - u₂| := by
    intro u₁ u₂ v
    suffices hle : ∀ a b : I, a ≤ b → jointCDF μ (b, v) - jointCDF μ (a, v) ≤ (b : ℝ) - a by
      rcases le_total u₁ u₂ with h | h
      · have hm : jointCDF μ (u₁, v) ≤ jointCDF μ (u₂, v) :=
          measureReal_mono (Set.prod_mono (Set.Iic_subset_Iic.2 h) Subset.rfl)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hm),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (show (u₁ : ℝ) ≤ u₂ from h))]
        exact hle u₁ u₂ h
      · have hm : jointCDF μ (u₂, v) ≤ jointCDF μ (u₁, v) :=
          measureReal_mono (Set.prod_mono (Set.Iic_subset_Iic.2 h) Subset.rfl)
        rw [abs_of_nonneg (sub_nonneg.2 hm),
          abs_of_nonneg (sub_nonneg.2 (show (u₂ : ℝ) ≤ u₁ from h))]
        exact hle u₂ u₁ h
    intro a b hab
    unfold jointCDF
    have hsub : Set.Iic a ×ˢ Set.Iic v ⊆ Set.Iic b ×ˢ Set.Iic v :=
      Set.prod_mono (Set.Iic_subset_Iic.2 hab) Subset.rfl
    rw [← measureReal_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic)]
    have hdiff : (Set.Iic b ×ˢ Set.Iic v) \ (Set.Iic a ×ˢ Set.Iic v) ⊆
        Prod.fst ⁻¹' Set.Ioc a b := by
      rintro ⟨x, y⟩ ⟨⟨hxb, hyv⟩, hnot⟩
      refine ⟨?_, hxb⟩
      by_contra hle_xa
      exact hnot ⟨not_lt.1 hle_xa, hyv⟩
    calc
      μ.real ((Set.Iic b ×ˢ Set.Iic v) \ (Set.Iic a ×ˢ Set.Iic v))
          ≤ μ.real (Prod.fst ⁻¹' Set.Ioc a b) := measureReal_mono hdiff
      _ = (μ.map Prod.fst).real (Set.Ioc a b) :=
            (map_measureReal_apply measurable_fst measurableSet_Ioc).symm
      _ = (volume : Measure I).real (Set.Ioc a b) := by rw [hX]
      _ = (b : ℝ) - a := by
            rw [measureReal_def, unitInterval.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.2 (show (a : ℝ) ≤ b from hab))]
  have hsnd : ∀ u v₁ v₂ : I, |jointCDF μ (u, v₁) - jointCDF μ (u, v₂)| ≤ |(v₁ : ℝ) - v₂| := by
    intro u v₁ v₂
    suffices hle : ∀ a b : I, a ≤ b → jointCDF μ (u, b) - jointCDF μ (u, a) ≤ (b : ℝ) - a by
      rcases le_total v₁ v₂ with h | h
      · have hm : jointCDF μ (u, v₁) ≤ jointCDF μ (u, v₂) :=
          measureReal_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 h))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hm),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (show (v₁ : ℝ) ≤ v₂ from h))]
        exact hle v₁ v₂ h
      · have hm : jointCDF μ (u, v₂) ≤ jointCDF μ (u, v₁) :=
          measureReal_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 h))
        rw [abs_of_nonneg (sub_nonneg.2 hm),
          abs_of_nonneg (sub_nonneg.2 (show (v₂ : ℝ) ≤ v₁ from h))]
        exact hle v₂ v₁ h
    intro a b hab
    unfold jointCDF
    have hsub : Set.Iic u ×ˢ Set.Iic a ⊆ Set.Iic u ×ˢ Set.Iic b :=
      Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 hab)
    rw [← measureReal_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic)]
    have hdiff : (Set.Iic u ×ˢ Set.Iic b) \ (Set.Iic u ×ˢ Set.Iic a) ⊆
        Prod.snd ⁻¹' Set.Ioc a b := by
      rintro ⟨x, y⟩ ⟨⟨hxu, hyb⟩, hnot⟩
      refine ⟨?_, hyb⟩
      by_contra hle_ya
      exact hnot ⟨hxu, not_lt.1 hle_ya⟩
    calc
      μ.real ((Set.Iic u ×ˢ Set.Iic b) \ (Set.Iic u ×ˢ Set.Iic a))
          ≤ μ.real (Prod.snd ⁻¹' Set.Ioc a b) := measureReal_mono hdiff
      _ = (μ.map Prod.snd).real (Set.Ioc a b) :=
            (map_measureReal_apply measurable_snd measurableSet_Ioc).symm
      _ = (volume : Measure I).real (Set.Ioc a b) := by rw [hY]
      _ = (b : ℝ) - a := by
            rw [measureReal_def, unitInterval.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.2 (show (a : ℝ) ≤ b from hab))]
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Real.dist_eq]
  have htri : |jointCDF μ p - jointCDF μ q| ≤
      |jointCDF μ (p.1, p.2) - jointCDF μ (q.1, p.2)| +
        |jointCDF μ (q.1, p.2) - jointCDF μ (q.1, q.2)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (jointCDF μ (p.1, p.2) - jointCDF μ (q.1, p.2))
        (jointCDF μ (q.1, p.2) - jointCDF μ (q.1, q.2))
  have hd1 : |(p.1 : ℝ) - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hd2 : |(p.2 : ℝ) - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h1 := hfst p.1 q.1 p.2
  have h2 := hsnd q.1 p.2 q.2
  norm_num
  linarith

private theorem continuous_centeredCopulaDiscrepancy (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    Continuous (centeredCopulaDiscrepancy μ) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have hD_cont : Continuous (copulaDiscrepancy μ) :=
    (continuous_jointCDF' μ hX hY).sub
      ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))
  have hD_b : ∀ p : I × I, |copulaDiscrepancy μ p| ≤ 2 := fun p => by
    unfold copulaDiscrepancy jointCDF
    have h0 : 0 ≤ μ.real (Set.Iic p.1 ×ˢ Set.Iic p.2) := measureReal_nonneg
    have h1 : μ.real (Set.Iic p.1 ×ˢ Set.Iic p.2) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_nonneg p.1.property.1 p.2.property.1
    have h3 : (p.1 : ℝ) * (p.2 : ℝ) ≤ 1 := by
      nlinarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]
    rw [abs_le]; constructor <;> linarith
  have hc1 : Continuous (fun p : I × I =>
      ∫ v : I, copulaDiscrepancy μ (p.1, v) ∂(volume : Measure I)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (2 : ℝ)) ?_ ?_
      (integrable_const 2) ?_
    · intro p
      exact (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro p
      exact ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hD_b (p.1, v)
    · exact ae_of_all _ fun v => hD_cont.comp (continuous_fst.prodMk continuous_const)
  have hc2 : Continuous (fun p : I × I =>
      ∫ u : I, copulaDiscrepancy μ (u, p.2) ∂(volume : Measure I)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (2 : ℝ)) ?_ ?_
      (integrable_const 2) ?_
    · intro p
      exact (hD_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro p
      exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hD_b (u, p.2)
    · exact ae_of_all _ fun u => hD_cont.comp (continuous_const.prodMk continuous_snd)
  unfold centeredCopulaDiscrepancy
  exact ((hD_cont.sub hc1).sub hc2).add continuous_const

private theorem centeredCopulaDiscrepancy_eq_integral_bernK1 (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (p : I × I) :
    centeredCopulaDiscrepancy μ p =
      ∫ q : I × I, bernK1 (p.1 : ℝ) (q.1 : ℝ) * bernK1 (p.2 : ℝ) (q.2 : ℝ) ∂μ := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have : IsProbabilityMeasure unitSquareUniform := isProb_unitSquareUniform
  let Ax : I → ℝ := fun u => (p.1 : ℝ) - (if u ≤ p.1 then 1 else 0)
  let Ay : I → ℝ := fun v => (p.2 : ℝ) - (if v ≤ p.2 then 1 else 0)
  let C : I → ℝ := fun u => 1 / 2 - (u : ℝ)
  have hAx_m : Measurable Ax :=
    measurable_const.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hAy_m : Measurable Ay :=
    measurable_const.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hC_m : Measurable C := measurable_const.sub measurable_subtypeVal
  have hAx_b : ∀ u : I, |Ax u| ≤ 1 := fun u => by
    dsimp only [Ax]; rw [abs_le]
    split_ifs <;> constructor <;> linarith [p.1.property.1, p.1.property.2]
  have hAy_b : ∀ v : I, |Ay v| ≤ 1 := fun v => by
    dsimp only [Ay]; rw [abs_le]
    split_ifs <;> constructor <;> linarith [p.2.property.1, p.2.property.2]
  have hC_b : ∀ u : I, |C u| ≤ 1 := fun u => by
    dsimp only [C]; rw [abs_le]; constructor <;> linarith [u.property.1, u.property.2]
  have h_int_AA : Integrable (fun q : I × I => Ax q.1 * Ay q.2) μ :=
    Integrable.of_bound
      ((hAx_m.comp measurable_fst).mul (hAy_m.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hAx_b q.1, hAy_b q.2, abs_nonneg (Ax q.1), abs_nonneg (Ay q.2)])
  have h_int_AC : Integrable (fun q : I × I => Ax q.1 * C q.2) μ :=
    Integrable.of_bound
      ((hAx_m.comp measurable_fst).mul (hC_m.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hAx_b q.1, hC_b q.2, abs_nonneg (Ax q.1), abs_nonneg (C q.2)])
  have h_int_CA : Integrable (fun q : I × I => C q.1 * Ay q.2) μ :=
    Integrable.of_bound
      ((hC_m.comp measurable_fst).mul (hAy_m.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hC_b q.1, hAy_b q.2, abs_nonneg (C q.1), abs_nonneg (Ay q.2)])
  have h_int_CC : Integrable (fun q : I × I => C q.1 * C q.2) μ :=
    Integrable.of_bound
      ((hC_m.comp measurable_fst).mul (hC_m.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hC_b q.1, hC_b q.2, abs_nonneg (C q.1), abs_nonneg (C q.2)])
  have h_t1 : (∫ q : I × I, Ax q.1 * Ay q.2 ∂μ) = copulaDiscrepancy μ p := by
    have hsplit : (fun q : I × I => Ax q.1 * Ay q.2) =
        fun q => ((p.1 : ℝ) * (p.2 : ℝ) - (p.1 : ℝ) * (if q.2 ≤ p.2 then 1 else 0) -
          (p.2 : ℝ) * (if q.1 ≤ p.1 then 1 else 0)) +
          (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator (fun _ => (1 : ℝ)) q := by
      funext q
      dsimp only [Ax, Ay]
      simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Iic]
      by_cases h1 : q.1 ≤ p.1 <;> by_cases h2 : q.2 ≤ p.2 <;> simp [h1, h2] <;> ring
    rw [hsplit]
    have hi0 : Integrable (fun _ : I × I => (p.1 : ℝ) * (p.2 : ℝ)) μ := integrable_const _
    have hi1 : Integrable (fun q : I × I => (p.1 : ℝ) * (if q.2 ≤ p.2 then 1 else 0)) μ :=
      Integrable.of_bound
        (measurable_const.mul (Measurable.ite (measurableSet_Iic.preimage measurable_snd)
          measurable_const measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs]; split_ifs <;>
            simp [abs_of_nonneg p.1.property.1, p.1.property.2])
    have hi2 : Integrable (fun q : I × I => (p.2 : ℝ) * (if q.1 ≤ p.1 then 1 else 0)) μ :=
      Integrable.of_bound
        (measurable_const.mul (Measurable.ite (measurableSet_Iic.preimage measurable_fst)
          measurable_const measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs]; split_ifs <;>
            simp [abs_of_nonneg p.2.property.1, p.2.property.2])
    have hi3 : Integrable (fun q : I × I =>
        (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator (fun _ => (1 : ℝ)) q) μ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Iic.prod measurableSet_Iic)
    rw [integral_add (int_sub' (int_sub' hi0 hi1) hi2) hi3, integral_sub (int_sub' hi0 hi1) hi2,
      integral_sub hi0 hi1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul,
      integral_copula_snd hY (Measurable.ite measurableSet_Iic measurable_const measurable_const),
      integral_copula_fst hX (Measurable.ite measurableSet_Iic measurable_const measurable_const),
      integral_unitInterval_Iic_one p.2, integral_unitInterval_Iic_one p.1,
      integral_indicator_const _ (measurableSet_Iic.prod measurableSet_Iic),
      smul_eq_mul, mul_one]
    unfold copulaDiscrepancy jointCDF
    ring
  have h_jointCDF_int_snd : ∀ x : I,
      (∫ v : I, jointCDF μ (x, v) ∂(volume : Measure I)) =
        ∫ q : I × I, (if q.1 ≤ x then (1 : ℝ) else 0) * (1 - (q.2 : ℝ)) ∂μ := by
    intro x
    let K : I × (I × I) → ℝ := fun vq =>
      if vq.2.1 ≤ x ∧ vq.2.2 ≤ vq.1 then 1 else 0
    have hK_m : Measurable K := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_le_fun' (measurable_fst.comp measurable_snd) measurable_const).inter
        (measurableSet_le_fun' (measurable_snd.comp measurable_snd) measurable_fst)
    have hK_int : Integrable K ((volume : Measure I).prod μ) :=
      Integrable.of_bound hK_m.aestronglyMeasurable 1 (ae_of_all _ fun vq => by
        rw [Real.norm_eq_abs]; dsimp only [K]; split_ifs <;> norm_num)
    have hlhs : (∫ v : I, jointCDF μ (x, v) ∂(volume : Measure I)) =
        ∫ v : I, (∫ q : I × I, K (v, q) ∂μ) ∂(volume : Measure I) := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      have hind : (fun q : I × I => K (v, q)) =
          (Set.Iic x ×ˢ Set.Iic v).indicator (fun _ => (1 : ℝ)) := by
        funext q; simp only [K, Set.indicator_apply, Set.mem_prod, Set.mem_Iic]
      rw [hind, integral_indicator_const _ (measurableSet_Iic.prod measurableSet_Iic),
        smul_eq_mul, mul_one, jointCDF]
    rw [hlhs, integral_integral_swap hK_int]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    have hq : (fun v : I => K (v, q)) =
        fun v => (if q.1 ≤ x then (1 : ℝ) else 0) * (if q.2 ≤ v then (1 : ℝ) else 0) := by
      funext v
      by_cases h1 : q.1 ≤ x <;> by_cases h2 : q.2 ≤ v <;> simp [K, h1, h2]
    rw [hq, integral_const_mul, integral_unitInterval_Ici_one q.2]
  have h_jointCDF_int_fst : ∀ y : I,
      (∫ u : I, jointCDF μ (u, y) ∂(volume : Measure I)) =
        ∫ q : I × I, (1 - (q.1 : ℝ)) * (if q.2 ≤ y then (1 : ℝ) else 0) ∂μ := by
    intro y
    let K : I × (I × I) → ℝ := fun uq =>
      if uq.2.1 ≤ uq.1 ∧ uq.2.2 ≤ y then 1 else 0
    have hK_m : Measurable K := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_le_fun' (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_le_fun' (measurable_snd.comp measurable_snd) measurable_const)
    have hK_int : Integrable K ((volume : Measure I).prod μ) :=
      Integrable.of_bound hK_m.aestronglyMeasurable 1 (ae_of_all _ fun uq => by
        rw [Real.norm_eq_abs]; dsimp only [K]; split_ifs <;> norm_num)
    have hlhs : (∫ u : I, jointCDF μ (u, y) ∂(volume : Measure I)) =
        ∫ u : I, (∫ q : I × I, K (u, q) ∂μ) ∂(volume : Measure I) := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      have hind : (fun q : I × I => K (u, q)) =
          (Set.Iic u ×ˢ Set.Iic y).indicator (fun _ => (1 : ℝ)) := by
        funext q; simp only [K, Set.indicator_apply, Set.mem_prod, Set.mem_Iic]
      rw [hind, integral_indicator_const _ (measurableSet_Iic.prod measurableSet_Iic),
        smul_eq_mul, mul_one, jointCDF]
    rw [hlhs, integral_integral_swap hK_int]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    have hq : (fun u : I => K (u, q)) =
        fun u => (if q.1 ≤ u then (1 : ℝ) else 0) * (if q.2 ≤ y then (1 : ℝ) else 0) := by
      funext u
      by_cases h1 : q.1 ≤ u <;> by_cases h2 : q.2 ≤ y <;> simp [K, h1, h2]
    rw [hq, integral_mul_const, integral_unitInterval_Ici_one q.1]
  have h_jointCDF_int_both :
      (∫ r : I × I, jointCDF μ r ∂unitSquareUniform) =
        ∫ q : I × I, (1 - (q.1 : ℝ)) * (1 - (q.2 : ℝ)) ∂μ := by
    let K : (I × I) × (I × I) → ℝ := fun rq =>
      if rq.2.1 ≤ rq.1.1 ∧ rq.2.2 ≤ rq.1.2 then 1 else 0
    have hK_m : Measurable K := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_le_fun' (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le_fun' (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_fst))
    have hK_int : Integrable K (unitSquareUniform.prod μ) :=
      Integrable.of_bound hK_m.aestronglyMeasurable 1 (ae_of_all _ fun rq => by
        rw [Real.norm_eq_abs]; dsimp only [K]; split_ifs <;> norm_num)
    have hlhs : (∫ r : I × I, jointCDF μ r ∂unitSquareUniform) =
        ∫ r : I × I, (∫ q : I × I, K (r, q) ∂μ) ∂unitSquareUniform := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      have hind : (fun q : I × I => K (r, q)) =
          (Set.Iic r.1 ×ˢ Set.Iic r.2).indicator (fun _ => (1 : ℝ)) := by
        funext q; simp only [K, Set.indicator_apply, Set.mem_prod, Set.mem_Iic]
      rw [hind, integral_indicator_const _ (measurableSet_Iic.prod measurableSet_Iic),
        smul_eq_mul, mul_one, jointCDF]
    rw [hlhs, integral_integral_swap hK_int]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    have hq : (fun r : I × I => K (r, q)) =
        fun r => (if q.1 ≤ r.1 then (1 : ℝ) else 0) * (if q.2 ≤ r.2 then (1 : ℝ) else 0) := by
      funext r
      by_cases h1 : q.1 ≤ r.1 <;> by_cases h2 : q.2 ≤ r.2 <;> simp [K, h1, h2]
    rw [hq, unitSquareUniform, Measure.volume_eq_prod,
      integral_prod_mul (f := fun u : I => if q.1 ≤ u then (1 : ℝ) else 0)
        (g := fun v : I => if q.2 ≤ v then (1 : ℝ) else 0),
      integral_unitInterval_Ici_one q.1, integral_unitInterval_Ici_one q.2]
  have h_int_Ax : (∫ q : I × I, Ax q.1 ∂μ) = 0 := by
    rw [integral_copula_fst hX hAx_m]
    have hi1 : Integrable (fun _ : I => (p.1 : ℝ)) (volume : Measure I) := integrable_const _
    have hi2 : Integrable (fun u : I => if u ≤ p.1 then (1 : ℝ) else 0) (volume : Measure I) := by
      have : (fun u : I => if u ≤ p.1 then (1 : ℝ) else 0) =
          (Set.Iic p.1).indicator (fun _ => (1 : ℝ)) := by funext u; simp [Set.indicator_apply]
      rw [this]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    dsimp only [Ax]
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul,
      integral_unitInterval_Iic_one p.1, sub_self]
  have h_int_Ay : (∫ q : I × I, Ay q.2 ∂μ) = 0 := by
    rw [integral_copula_snd hY hAy_m]
    have hi1 : Integrable (fun _ : I => (p.2 : ℝ)) (volume : Measure I) := integrable_const _
    have hi2 : Integrable (fun v : I => if v ≤ p.2 then (1 : ℝ) else 0) (volume : Measure I) := by
      have : (fun v : I => if v ≤ p.2 then (1 : ℝ) else 0) =
          (Set.Iic p.2).indicator (fun _ => (1 : ℝ)) := by funext v; simp [Set.indicator_apply]
      rw [this]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    dsimp only [Ay]
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul,
      integral_unitInterval_Iic_one p.2, sub_self]
  have h_int_Cx : (∫ q : I × I, C q.1 ∂μ) = 0 := by
    rw [integral_copula_fst hX hC_m]
    have hi1 : Integrable (fun _ : I => (1 / 2 : ℝ)) (volume : Measure I) := integrable_const _
    have hi2 : Integrable (fun u : I => (u : ℝ)) (volume : Measure I) :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [C]
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul]
    have h1 := integral_unitInterval_pow' 1
    norm_num at h1
    rw [h1, sub_self]
  have h_int_Cy : (∫ q : I × I, C q.2 ∂μ) = 0 := by
    rw [integral_copula_snd hY hC_m]
    have hi1 : Integrable (fun _ : I => (1 / 2 : ℝ)) (volume : Measure I) := integrable_const _
    have hi2 : Integrable (fun v : I => (v : ℝ)) (volume : Measure I) :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [C]
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul]
    have h1 := integral_unitInterval_pow' 1
    norm_num at h1
    rw [h1, sub_self]
  have h_t2 : (∫ v : I, copulaDiscrepancy μ (p.1, v) ∂(volume : Measure I)) =
      -(∫ q : I × I, Ax q.1 * C q.2 ∂μ) := by
    have hcdf_m : Measurable (fun v : I => jointCDF μ (p.1, v)) :=
      (Monotone.measurable fun v1 v2 hv =>
        measureReal_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 hv)))
    have hcdf_int : Integrable (fun v : I => jointCDF μ (p.1, v)) (volume : Measure I) :=
      Integrable.of_bound hcdf_m.aestronglyMeasurable 1 (ae_of_all _ fun v => by
        unfold jointCDF
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hlin_int : Integrable (fun v : I => (p.1 : ℝ) * (v : ℝ)) (volume : Measure I) :=
      (continuous_const.mul continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold copulaDiscrepancy
    rw [integral_sub hcdf_int hlin_int, h_jointCDF_int_snd p.1, integral_const_mul,
      integral_unitInterval_id']
    have heq_f : (fun q : I × I => (if q.1 ≤ p.1 then (1 : ℝ) else 0) * (1 - (q.2 : ℝ))) =
        fun q => -(Ax q.1 * C q.2) - (1 / 2 : ℝ) * Ax q.1 +
          (p.1 : ℝ) * C q.2 + (p.1 : ℝ) * (1 / 2) := by
      funext q; dsimp only [Ax, C]; ring
    rw [heq_f]
    have h1 : Integrable (fun q : I × I => -(Ax q.1 * C q.2)) μ := h_int_AC.neg
    have h2 : Integrable (fun q : I × I => (1 / 2 : ℝ) * Ax q.1) μ :=
      (Integrable.of_bound (hAx_m.comp measurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hAx_b q.1)).const_mul _
    have h3 : Integrable (fun q : I × I => (p.1 : ℝ) * C q.2) μ :=
      (Integrable.of_bound (hC_m.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC_b q.2)).const_mul _
    have h4 : Integrable (fun _ : I × I => (p.1 : ℝ) * (1 / 2)) μ := integrable_const _
    rw [integral_add (int_add' (int_sub' h1 h2) h3) h4, integral_add (int_sub' h1 h2) h3,
      integral_sub h1 h2, integral_neg, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, h_int_Ax, h_int_Cy]
    ring
  have h_t3 : (∫ u : I, copulaDiscrepancy μ (u, p.2) ∂(volume : Measure I)) =
      -(∫ q : I × I, C q.1 * Ay q.2 ∂μ) := by
    have hcdf_m : Measurable (fun u : I => jointCDF μ (u, p.2)) :=
      (Monotone.measurable fun u1 u2 hu =>
        measureReal_mono (Set.prod_mono (Set.Iic_subset_Iic.2 hu) Subset.rfl))
    have hcdf_int : Integrable (fun u : I => jointCDF μ (u, p.2)) (volume : Measure I) :=
      Integrable.of_bound hcdf_m.aestronglyMeasurable 1 (ae_of_all _ fun u => by
        unfold jointCDF
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hlin_int : Integrable (fun u : I => (u : ℝ) * (p.2 : ℝ)) (volume : Measure I) :=
      (continuous_subtypeVal.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold copulaDiscrepancy
    rw [integral_sub hcdf_int hlin_int, h_jointCDF_int_fst p.2, integral_mul_const,
      integral_unitInterval_id']
    have heq_f : (fun q : I × I => (1 - (q.1 : ℝ)) * (if q.2 ≤ p.2 then (1 : ℝ) else 0)) =
        fun q => -(C q.1 * Ay q.2) - (1 / 2 : ℝ) * Ay q.2 +
          (p.2 : ℝ) * C q.1 + (1 / 2) * (p.2 : ℝ) := by
      funext q; dsimp only [Ay, C]; ring
    rw [heq_f]
    have h1 : Integrable (fun q : I × I => -(C q.1 * Ay q.2)) μ := h_int_CA.neg
    have h2 : Integrable (fun q : I × I => (1 / 2 : ℝ) * Ay q.2) μ :=
      (Integrable.of_bound (hAy_m.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hAy_b q.2)).const_mul _
    have h3 : Integrable (fun q : I × I => (p.2 : ℝ) * C q.1) μ :=
      (Integrable.of_bound (hC_m.comp measurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC_b q.1)).const_mul _
    have h4 : Integrable (fun _ : I × I => (1 / 2 : ℝ) * (p.2 : ℝ)) μ := integrable_const _
    rw [integral_add (int_add' (int_sub' h1 h2) h3) h4, integral_add (int_sub' h1 h2) h3,
      integral_sub h1 h2, integral_neg, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, h_int_Ay, h_int_Cx]
    ring
  have h_t4 : (∫ r : I × I, copulaDiscrepancy μ r ∂unitSquareUniform) =
      ∫ q : I × I, C q.1 * C q.2 ∂μ := by
    have hcdf_m : Measurable (jointCDF μ) := (continuous_jointCDF' μ hX hY).measurable
    have hcdf_int : Integrable (jointCDF μ) unitSquareUniform :=
      Integrable.of_bound hcdf_m.aestronglyMeasurable 1 (ae_of_all _ fun r => by
        unfold jointCDF
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hlin_int : Integrable (fun r : I × I => (r.1 : ℝ) * (r.2 : ℝ)) unitSquareUniform :=
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold copulaDiscrepancy
    rw [integral_sub hcdf_int hlin_int, h_jointCDF_int_both]
    have hlin_val : (∫ r : I × I, (r.1 : ℝ) * (r.2 : ℝ) ∂unitSquareUniform) = 1 / 4 := by
      rw [unitSquareUniform, Measure.volume_eq_prod,
        integral_prod_mul (f := fun u : I => (u : ℝ)) (g := fun v : I => (v : ℝ))]
      have h1 := integral_unitInterval_pow' 1
      norm_num at h1
      rw [h1]
      norm_num
    rw [hlin_val]
    have heq_f : (fun q : I × I => (1 - (q.1 : ℝ)) * (1 - (q.2 : ℝ))) =
        fun q => C q.1 * C q.2 + (1 / 2 : ℝ) * C q.1 + (1 / 2 : ℝ) * C q.2 + 1 / 4 := by
      funext q; dsimp only [C]; ring
    rw [heq_f]
    have h1 : Integrable (fun q : I × I => (1 / 2 : ℝ) * C q.1) μ :=
      (Integrable.of_bound (hC_m.comp measurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC_b q.1)).const_mul _
    have h2 : Integrable (fun q : I × I => (1 / 2 : ℝ) * C q.2) μ :=
      (Integrable.of_bound (hC_m.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC_b q.2)).const_mul _
    have h3 : Integrable (fun _ : I × I => (1 / 4 : ℝ)) μ := integrable_const _
    rw [integral_add (int_add' (int_add' h_int_CC h1) h2) h3,
      integral_add (int_add' h_int_CC h1) h2,
      integral_add h_int_CC h1, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, h_int_Cx, h_int_Cy]
    ring
  have hprod_split : (fun q : I × I => bernK1 (p.1 : ℝ) (q.1 : ℝ) * bernK1 (p.2 : ℝ) (q.2 : ℝ)) =
      fun q => (Ax q.1 * Ay q.2 + Ax q.1 * C q.2) + (C q.1 * Ay q.2 + C q.1 * C q.2) := by
    funext q
    simp only [bernK1, Ax, Ay, C, Subtype.coe_le_coe]
    ring
  rw [hprod_split, integral_add (int_add' h_int_AA h_int_AC) (int_add' h_int_CA h_int_CC),
    integral_add h_int_AA h_int_AC, integral_add h_int_CA h_int_CC]
  unfold centeredCopulaDiscrepancy
  rw [h_t1, h_t2, h_t3, h_t4]
  ring

private theorem abs_centeredCopulaDiscrepancy_le (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (p : I × I) :
    |centeredCopulaDiscrepancy μ p| ≤ 1 := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  rw [centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY p]
  have hle : |∫ q : I × I, bernK1 (p.1 : ℝ) (q.1 : ℝ) * bernK1 (p.2 : ℝ) (q.2 : ℝ) ∂μ| ≤
      ∫ q : I × I, |bernK1 (p.1 : ℝ) (q.1 : ℝ) * bernK1 (p.2 : ℝ) (q.2 : ℝ)| ∂μ :=
    abs_integral_le_integral_abs
  refine hle.trans ?_
  calc
    (∫ q : I × I, |bernK1 (p.1 : ℝ) (q.1 : ℝ) * bernK1 (p.2 : ℝ) (q.2 : ℝ)| ∂μ)
        ≤ ∫ _ : I × I, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1)
            (ae_of_all _ fun q => ?_)
          dsimp only
          rw [abs_mul]
          nlinarith [abs_bernK1_le (x := p.1) (u := q.1), abs_bernK1_le (x := p.2) (u := q.2),
            abs_nonneg (bernK1 (p.1 : ℝ) (q.1 : ℝ)), abs_nonneg (bernK1 (p.2 : ℝ) (q.2 : ℝ))]
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

private theorem measurable_centeredCopulaDiscrepancy (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    Measurable (centeredCopulaDiscrepancy μ) :=
  (continuous_centeredCopulaDiscrepancy μ hX hY).measurable

private theorem integral_centeredCopulaDiscrepancy_fst (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (y : I) :
    (∫ x : I, centeredCopulaDiscrepancy μ (x, y) ∂(volume : Measure I)) = 0 := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  simp_rw [centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY]
  have hm : Measurable (fun xq : I × (I × I) =>
      bernK1 (xq.1 : ℝ) (xq.2.1 : ℝ) * bernK1 (y : ℝ) (xq.2.2 : ℝ)) :=
    (measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
      (measurable_bernK1_I measurable_const (by fun_prop))
  have hint : Integrable (Function.uncurry fun (x : I) (q : I × I) =>
      bernK1 (x : ℝ) (q.1 : ℝ) * bernK1 (y : ℝ) (q.2 : ℝ))
      ((volume : Measure I).prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun xq => by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_bernK1_le (x := xq.1) (u := xq.2.1), abs_bernK1_le (x := y) (u := xq.2.2),
        abs_nonneg (bernK1 (xq.1 : ℝ) (xq.2.1 : ℝ)), abs_nonneg (bernK1 (y : ℝ) (xq.2.2 : ℝ))])
  rw [integral_integral_swap hint]
  have hinner : ∀ q : I × I,
      (∫ x : I, bernK1 (x : ℝ) (q.1 : ℝ) * bernK1 (y : ℝ) (q.2 : ℝ) ∂(volume : Measure I)) = 0 := by
    intro q
    rw [integral_mul_const, integral_bernK1_left q.1, zero_mul]
  simp_rw [hinner]
  simp

private theorem integral_centeredCopulaDiscrepancy_snd (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (x : I) :
    (∫ y : I, centeredCopulaDiscrepancy μ (x, y) ∂(volume : Measure I)) = 0 := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  simp_rw [centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY]
  have hm : Measurable (fun yq : I × (I × I) =>
      bernK1 (x : ℝ) (yq.2.1 : ℝ) * bernK1 (yq.1 : ℝ) (yq.2.2 : ℝ)) :=
    (measurable_bernK1_I measurable_const (by fun_prop)).mul
      (measurable_bernK1_I (by fun_prop) (by fun_prop))
  have hint : Integrable (Function.uncurry fun (y : I) (q : I × I) =>
      bernK1 (x : ℝ) (q.1 : ℝ) * bernK1 (y : ℝ) (q.2 : ℝ))
      ((volume : Measure I).prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun yq => by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_bernK1_le (x := x) (u := yq.2.1), abs_bernK1_le (x := yq.1) (u := yq.2.2),
        abs_nonneg (bernK1 (x : ℝ) (yq.2.1 : ℝ)), abs_nonneg (bernK1 (yq.1 : ℝ) (yq.2.2 : ℝ))])
  rw [integral_integral_swap hint]
  have hinner : ∀ q : I × I,
      (∫ y : I, bernK1 (x : ℝ) (q.1 : ℝ) * bernK1 (y : ℝ) (q.2 : ℝ) ∂(volume : Measure I)) = 0 := by
    intro q
    rw [integral_const_mul, integral_bernK1_left q.2, mul_zero]
  simp_rw [hinner]
  simp

private def tz2 (μ : Measure (I × I)) (u w : I × I) : ℝ :=
  ∫ v : I × I, compSign u v * compSign v w ∂μ

private def partA (u w : I × I) : ℝ :=
  (1 - 2 * |(u.1 : ℝ) - (w.1 : ℝ)|) * (1 - 2 * |(u.2 : ℝ) - (w.2 : ℝ)|)

private def partB (μ : Measure (I × I)) (u w : I × I) : ℝ :=
  4 * sgnLt (u.1 : ℝ) (w.1 : ℝ) * sgnLt (u.2 : ℝ) (w.2 : ℝ) *
    (centeredCopulaDiscrepancy μ u + centeredCopulaDiscrepancy μ w -
      centeredCopulaDiscrepancy μ (u.1, w.2) - centeredCopulaDiscrepancy μ (w.1, u.2))

private theorem tz2_eq_partA_add_partB (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I))
    {u w : I × I} (hx : u.1 ≠ w.1) (hy : u.2 ≠ w.2) :
    tz2 μ u w = partA u w + partB μ u w := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have hx' : (u.1 : ℝ) ≠ (w.1 : ℝ) := fun h => hx (Subtype.ext h)
  have hy' : (u.2 : ℝ) ≠ (w.2 : ℝ) := fun h => hy (Subtype.ext h)
  let ax : ℝ := 2 * |(u.1 : ℝ) - (w.1 : ℝ)| - 1
  let ay : ℝ := 2 * |(u.2 : ℝ) - (w.2 : ℝ)| - 1
  let sx : ℝ := 2 * sgnLt (u.1 : ℝ) (w.1 : ℝ)
  let sy : ℝ := 2 * sgnLt (u.2 : ℝ) (w.2 : ℝ)
  let dx : I → ℝ := fun t => bernK1 (u.1 : ℝ) (t : ℝ) - bernK1 (w.1 : ℝ) (t : ℝ)
  let dy : I → ℝ := fun t => bernK1 (u.2 : ℝ) (t : ℝ) - bernK1 (w.2 : ℝ) (t : ℝ)
  have hae : (fun v : I × I => compSign u v * compSign v w) =ᵐ[μ]
      fun v => (ax + sx * dx v.1) * (ay + sy * dy v.2) := by
    filter_upwards [copula_singleton_fst_null μ hX u.1, copula_singleton_fst_null μ hX w.1,
      copula_singleton_snd_null μ hY u.2, copula_singleton_snd_null μ hY w.2] with v hv1 hv2 hv3 hv4
    rw [compSign_eq_sgnLt_mul hv1.symm hv3.symm, compSign_eq_sgnLt_mul hv2 hv4]
    have hre : sgnLt (u.1 : ℝ) (v.1 : ℝ) * sgnLt (u.2 : ℝ) (v.2 : ℝ) *
        (sgnLt (v.1 : ℝ) (w.1 : ℝ) * sgnLt (v.2 : ℝ) (w.2 : ℝ)) =
        (sgnLt (u.1 : ℝ) (v.1 : ℝ) * sgnLt (v.1 : ℝ) (w.1 : ℝ)) *
        (sgnLt (u.2 : ℝ) (v.2 : ℝ) * sgnLt (v.2 : ℝ) (w.2 : ℝ)) := by ring
    rw [hre,
      sgnLt_mul_eq hx' (fun h => hv1 (Subtype.ext h)) (fun h => hv2 (Subtype.ext h)),
      sgnLt_mul_eq hy' (fun h => hv3 (Subtype.ext h)) (fun h => hv4 (Subtype.ext h))]
  rw [tz2, integral_congr_ae hae]
  have hdx_m : Measurable dx :=
    (measurable_bernK1.comp (measurable_const.prodMk measurable_subtypeVal)).sub
      (measurable_bernK1.comp (measurable_const.prodMk measurable_subtypeVal))
  have hdy_m : Measurable dy :=
    (measurable_bernK1.comp (measurable_const.prodMk measurable_subtypeVal)).sub
      (measurable_bernK1.comp (measurable_const.prodMk measurable_subtypeVal))
  have hdx_b : ∀ t : I, |dx t| ≤ 2 := fun t => by
    dsimp only [dx]
    have h1 := abs_sub_le (bernK1 (u.1 : ℝ) (t : ℝ)) 0 (bernK1 (w.1 : ℝ) (t : ℝ))
    rw [sub_zero, zero_sub, abs_neg] at h1
    linarith [abs_bernK1_le (x := u.1) (u := t), abs_bernK1_le (x := w.1) (u := t)]
  have hdy_b : ∀ t : I, |dy t| ≤ 2 := fun t => by
    dsimp only [dy]
    have h1 := abs_sub_le (bernK1 (u.2 : ℝ) (t : ℝ)) 0 (bernK1 (w.2 : ℝ) (t : ℝ))
    rw [sub_zero, zero_sub, abs_neg] at h1
    linarith [abs_bernK1_le (x := u.2) (u := t), abs_bernK1_le (x := w.2) (u := t)]
  have h_int_dx : (∫ v : I × I, dx v.1 ∂μ) = 0 := by
    rw [integral_copula_fst hX hdx_m]
    have hi1 : Integrable (fun t : I => bernK1 (u.1 : ℝ) (t : ℝ)) (volume : Measure I) :=
      Integrable.of_bound
        (measurable_bernK1_I measurable_const measurable_id).aestronglyMeasurable
        1 (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_bernK1_le)
    have hi2 : Integrable (fun t : I => bernK1 (w.1 : ℝ) (t : ℝ)) (volume : Measure I) :=
      Integrable.of_bound
        (measurable_bernK1_I measurable_const measurable_id).aestronglyMeasurable
        1 (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_bernK1_le)
    dsimp only [dx]
    rw [integral_sub hi1 hi2, integral_bernK1_right u.1, integral_bernK1_right w.1, sub_self]
  have h_int_dy : (∫ v : I × I, dy v.2 ∂μ) = 0 := by
    rw [integral_copula_snd hY hdy_m]
    have hi1 : Integrable (fun t : I => bernK1 (u.2 : ℝ) (t : ℝ)) (volume : Measure I) :=
      Integrable.of_bound
        (measurable_bernK1_I measurable_const measurable_id).aestronglyMeasurable
        1 (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_bernK1_le)
    have hi2 : Integrable (fun t : I => bernK1 (w.2 : ℝ) (t : ℝ)) (volume : Measure I) :=
      Integrable.of_bound
        (measurable_bernK1_I measurable_const measurable_id).aestronglyMeasurable
        1 (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_bernK1_le)
    dsimp only [dy]
    rw [integral_sub hi1 hi2, integral_bernK1_right u.2, integral_bernK1_right w.2, sub_self]
  have h_int_dxy : (∫ v : I × I, dx v.1 * dy v.2 ∂μ) =
      centeredCopulaDiscrepancy μ u + centeredCopulaDiscrepancy μ w -
        centeredCopulaDiscrepancy μ (u.1, w.2) - centeredCopulaDiscrepancy μ (w.1, u.2) := by
    have hK_int : ∀ a b : I, Integrable
        (fun v : I × I => bernK1 (a : ℝ) (v.1 : ℝ) * bernK1 (b : ℝ) (v.2 : ℝ)) μ := by
      intro a b
      refine Integrable.of_bound
        ((measurable_bernK1.comp (measurable_const.prodMk
            (measurable_subtypeVal.comp measurable_fst))).mul
          (measurable_bernK1.comp (measurable_const.prodMk
            (measurable_subtypeVal.comp measurable_snd)))).aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_bernK1_le (x := a) (u := v.1), abs_bernK1_le (x := b) (u := v.2),
            abs_nonneg (bernK1 (a : ℝ) (v.1 : ℝ)), abs_nonneg (bernK1 (b : ℝ) (v.2 : ℝ))])
    have hexp : (fun v : I × I => dx v.1 * dy v.2) =
        fun v => (bernK1 (u.1 : ℝ) (v.1 : ℝ) * bernK1 (u.2 : ℝ) (v.2 : ℝ) +
          bernK1 (w.1 : ℝ) (v.1 : ℝ) * bernK1 (w.2 : ℝ) (v.2 : ℝ)) -
          bernK1 (u.1 : ℝ) (v.1 : ℝ) * bernK1 (w.2 : ℝ) (v.2 : ℝ) -
          bernK1 (w.1 : ℝ) (v.1 : ℝ) * bernK1 (u.2 : ℝ) (v.2 : ℝ) := by
      funext v; dsimp only [dx, dy]; ring
    rw [hexp, integral_sub (int_sub' (int_add' (hK_int u.1 u.2) (hK_int w.1 w.2)) (hK_int u.1 w.2))
        (hK_int w.1 u.2),
      integral_sub (int_add' (hK_int u.1 u.2) (hK_int w.1 w.2)) (hK_int u.1 w.2),
      integral_add (hK_int u.1 u.2) (hK_int w.1 w.2),
      ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY u,
      ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY w,
      ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY (u.1, w.2),
      ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY (w.1, u.2)]
  have hexpand : (fun v : I × I => (ax + sx * dx v.1) * (ay + sy * dy v.2)) =
      fun v => (ax * ay + (ax * sy) * dy v.2) +
        ((ay * sx) * dx v.1 + (sx * sy) * (dx v.1 * dy v.2)) := by
    funext v; ring
  rw [hexpand]
  have hi0 : Integrable (fun _ : I × I => ax * ay) μ := integrable_const _
  have hi1 : Integrable (fun v : I × I => (ax * sy) * dy v.2) μ :=
    (Integrable.of_bound (hdy_m.comp measurable_snd).aestronglyMeasurable 2
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hdy_b v.2)).const_mul _
  have hi2 : Integrable (fun v : I × I => (ay * sx) * dx v.1) μ :=
    (Integrable.of_bound (hdx_m.comp measurable_fst).aestronglyMeasurable 2
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hdx_b v.1)).const_mul _
  have hi3 : Integrable (fun v : I × I => (sx * sy) * (dx v.1 * dy v.2)) μ := by
    have htmp : Integrable (fun v : I × I => dx v.1 * dy v.2) μ :=
      Integrable.of_bound
        ((hdx_m.comp measurable_fst).mul (hdy_m.comp measurable_snd)).aestronglyMeasurable 4
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hdx_b v.1, hdy_b v.2, abs_nonneg (dx v.1), abs_nonneg (dy v.2)])
    exact htmp.const_mul _
  rw [integral_add (int_add' hi0 hi1) (int_add' hi2 hi3), integral_add hi0 hi1,
    integral_add hi2 hi3,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, h_int_dx, h_int_dy, h_int_dxy]
  unfold partA partB
  dsimp only [ax, ay, sx, sy]
  ring

private theorem orderOnlyFourEventStat_eq_integral_tz2_sq (μ : Measure (I × I))
    [IsProbabilityMeasure μ] :
    orderOnlyFourEventStat μ =
      (∫ pq : (I × I) × (I × I), tz2 μ pq.1 pq.2 ^ 2 ∂(μ.prod μ)) - 1 / 9 := by
  let P4 := Measure.pi fun _ : Fin 4 => μ
  let e : (Fin 4 → I × I) ≃ᵐ ((I × I) × (I × I)) × ((I × I) × (I × I)) :=
    { toFun := fun v => ((v 0, v 2), (v 1, v 3))
      invFun := fun t => ![t.1.1, t.2.1, t.1.2, t.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
      measurable_toFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)).prodMk
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 3))
      measurable_invFun := by
        refine Measurable.of_eval fun i => ?_
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd.comp measurable_snd }
  have hsymm : MeasurePreserving e.symm ((μ.prod μ).prod (μ.prod μ)) P4 := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [e.symm.map_apply]
    have hpre : e.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 2) ×ˢ (s 1 ×ˢ s 3) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨⟨h 0, h 2⟩, ⟨h 1, h 3⟩⟩
      · rintro ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  have hmp : MeasurePreserving e P4 ((μ.prod μ).prod (μ.prod μ)) := hsymm.symm e.symm
  let F : ((I × I) × (I × I)) × ((I × I) × (I × I)) → ℝ := fun t =>
    (compSign t.1.1 t.2.1 * compSign t.2.1 t.1.2) *
      (compSign t.1.1 t.2.2 * compSign t.2.2 t.1.2)
  have hF_m : Measurable F := by
    let T := ((I × I) × (I × I)) × ((I × I) × (I × I))
    have ht11 : Measurable (fun t : T => t.1.1) := by fun_prop
    have ht12 : Measurable (fun t : T => t.1.2) := by fun_prop
    have ht21 : Measurable (fun t : T => t.2.1) := by fun_prop
    have ht22 : Measurable (fun t : T => t.2.2) := by fun_prop
    exact ((measurable_compSign_comp ht11 ht21).mul (measurable_compSign_comp ht21 ht12)).mul
      ((measurable_compSign_comp ht11 ht22).mul (measurable_compSign_comp ht22 ht12))
  have hF_int : Integrable F ((μ.prod μ).prod (μ.prod μ)) :=
    Integrable.of_bound hF_m.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      simp only [F, abs_mul, abs_compSign, mul_one, le_refl])
  have hFe : (fun v : Fin 4 → I × I => F (e v)) =
      fun v => compSign (v 0) (v 1) * compSign (v 1) (v 2) *
        compSign (v 2) (v 3) * compSign (v 3) (v 0) := by
    funext v
    change (compSign (v 0) (v 1) * compSign (v 1) (v 2)) *
      (compSign (v 0) (v 3) * compSign (v 3) (v 2)) = _
    rw [compSign_symm (v 0) (v 3), compSign_symm (v 3) (v 2)]
    ring
  have hFe_int : Integrable (fun v : Fin 4 → I × I => F (e v)) P4 :=
    Integrable.of_bound (hF_m.comp e.measurable).aestronglyMeasurable 1 (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]
      simp only [F, e, abs_mul, abs_compSign, mul_one, le_refl])
  unfold orderOnlyFourEventStat orderCycleScore
  rw [show (fun v : Fin 4 → I × I => compSign (v 0) (v 1) * compSign (v 1) (v 2) *
      compSign (v 2) (v 3) * compSign (v 3) (v 0) - 1 / 9) =
      fun v => F (e v) - 1 / 9 by funext v; rw [congrFun hFe v],
    integral_sub hFe_int (integrable_const _), integral_const, probReal_univ, one_smul]
  congr 1
  have hmap := integral_map (μ := P4) (φ := e) hmp.measurable.aemeasurable hF_m.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [← hmap, integral_prod F hF_int]
  refine integral_congr_ae (ae_of_all _ fun pq => ?_)
  dsimp only [F]
  rw [integral_prod_mul (f := fun v1 => compSign pq.1 v1 * compSign v1 pq.2)
    (g := fun v3 => compSign pq.1 v3 * compSign v3 pq.2), sq, tz2]

private theorem integral_bernB2_mul_bernB2 (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (∫ pq : (I × I) × (I × I),
        bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|
        ∂(μ.prod μ)) =
      4 * (∫ r : I × I, centeredCopulaDiscrepancy μ r ^ 2 ∂unitSquareUniform) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have : IsProbabilityMeasure unitSquareUniform := isProb_unitSquareUniform
  let K : ((I × I) × (I × I)) × (I × I) → ℝ := fun pqr =>
    (bernK1 (pqr.2.1 : ℝ) (pqr.1.1.1 : ℝ) * bernK1 (pqr.2.2 : ℝ) (pqr.1.1.2 : ℝ)) *
      (bernK1 (pqr.2.1 : ℝ) (pqr.1.2.1 : ℝ) * bernK1 (pqr.2.2 : ℝ) (pqr.1.2.2 : ℝ))
  have hK_m : Measurable K := by
    have h1 : Measurable (fun pqr : ((I × I) × (I × I)) × (I × I) =>
        bernK1 (pqr.2.1 : ℝ) (pqr.1.1.1 : ℝ)) :=
      measurable_bernK1_I (by fun_prop) (by fun_prop)
    have h2 : Measurable (fun pqr : ((I × I) × (I × I)) × (I × I) =>
        bernK1 (pqr.2.2 : ℝ) (pqr.1.1.2 : ℝ)) :=
      measurable_bernK1_I (by fun_prop) (by fun_prop)
    have h3 : Measurable (fun pqr : ((I × I) × (I × I)) × (I × I) =>
        bernK1 (pqr.2.1 : ℝ) (pqr.1.2.1 : ℝ)) :=
      measurable_bernK1_I (by fun_prop) (by fun_prop)
    have h4 : Measurable (fun pqr : ((I × I) × (I × I)) × (I × I) =>
        bernK1 (pqr.2.2 : ℝ) (pqr.1.2.2 : ℝ)) :=
      measurable_bernK1_I (by fun_prop) (by fun_prop)
    exact (h1.mul h2).mul (h3.mul h4)
  have hK_int : Integrable K ((μ.prod μ).prod unitSquareUniform) :=
    Integrable.of_bound hK_m.aestronglyMeasurable 1 (ae_of_all _ fun pqr => by
      rw [Real.norm_eq_abs]
      simp only [K, abs_mul]
      have b1 := abs_bernK1_le (x := pqr.2.1) (u := pqr.1.1.1)
      have b2 := abs_bernK1_le (x := pqr.2.2) (u := pqr.1.1.2)
      have b3 := abs_bernK1_le (x := pqr.2.1) (u := pqr.1.2.1)
      have b4 := abs_bernK1_le (x := pqr.2.2) (u := pqr.1.2.2)
      have n1 : 0 ≤ |bernK1 (pqr.2.1 : ℝ) (pqr.1.1.1 : ℝ)| := abs_nonneg _
      have n2 : 0 ≤ |bernK1 (pqr.2.2 : ℝ) (pqr.1.1.2 : ℝ)| := abs_nonneg _
      have n3 : 0 ≤ |bernK1 (pqr.2.1 : ℝ) (pqr.1.2.1 : ℝ)| := abs_nonneg _
      have n4 : 0 ≤ |bernK1 (pqr.2.2 : ℝ) (pqr.1.2.2 : ℝ)| := abs_nonneg _
      have p12 : |bernK1 (pqr.2.1 : ℝ) (pqr.1.1.1 : ℝ)| *
          |bernK1 (pqr.2.2 : ℝ) (pqr.1.1.2 : ℝ)| ≤ 1 := by
        nlinarith
      have p34 : |bernK1 (pqr.2.1 : ℝ) (pqr.1.2.1 : ℝ)| *
          |bernK1 (pqr.2.2 : ℝ) (pqr.1.2.2 : ℝ)| ≤ 1 := by
        nlinarith
      nlinarith [mul_nonneg n1 n2, mul_nonneg n3 n4])
  have hlhs : ∀ pq : (I × I) × (I × I),
      bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)| =
        4 * ∫ r : I × I, K (pq, r) ∂unitSquareUniform := by
    intro pq
    have hsplit : (fun r : I × I => K (pq, r)) =
        fun r => (bernK1 (r.1 : ℝ) (pq.1.1 : ℝ) * bernK1 (r.1 : ℝ) (pq.2.1 : ℝ)) *
          (bernK1 (r.2 : ℝ) (pq.1.2 : ℝ) * bernK1 (r.2 : ℝ) (pq.2.2 : ℝ)) := by
      funext r; dsimp only [K]; ring
    rw [hsplit, unitSquareUniform, Measure.volume_eq_prod,
      integral_prod_mul
        (f := fun u : I => bernK1 (u : ℝ) (pq.1.1 : ℝ) * bernK1 (u : ℝ) (pq.2.1 : ℝ))
        (g := fun v : I => bernK1 (v : ℝ) (pq.1.2 : ℝ) * bernK1 (v : ℝ) (pq.2.2 : ℝ)),
      bern_id1c_left pq.1.1 pq.2.1, bern_id1c_left pq.1.2 pq.2.2]
    ring
  simp_rw [hlhs]
  rw [integral_const_mul, integral_integral_swap hK_int]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only [K]
  rw [integral_prod_mul
      (f := fun p : I × I => bernK1 (r.1 : ℝ) (p.1 : ℝ) * bernK1 (r.2 : ℝ) (p.2 : ℝ))
      (g := fun q : I × I => bernK1 (r.1 : ℝ) (q.1 : ℝ) * bernK1 (r.2 : ℝ) (q.2 : ℝ)),
    ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY r, sq]

private theorem integral_partA_sq (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (∫ pq : (I × I) × (I × I), partA pq.1 pq.2 ^ 2 ∂(μ.prod μ)) - 1 / 9 =
      64 * (∫ r : I × I, centeredCopulaDiscrepancy μ r ^ 2 ∂unitSquareUniform) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have hexpand : (fun pq : (I × I) × (I × I) => partA pq.1 pq.2 ^ 2) =
      fun pq => (1 / 9 : ℝ) +
        (4 / 3 : ℝ) * bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| +
        (4 / 3 : ℝ) * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)| +
        16 * (bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) := by
    funext pq
    unfold partA
    rw [mul_pow, bern_id1a, bern_id1a]
    ring
  rw [hexpand]
  have hb2x_m : Measurable (fun pq : (I × I) × (I × I) =>
      bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) :=
    measurable_bernB2_I (by fun_prop) (by fun_prop)
  have hb2y_m : Measurable (fun pq : (I × I) × (I × I) =>
      bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) :=
    measurable_bernB2_I (by fun_prop) (by fun_prop)
  have hi0 : Integrable (fun _ : (I × I) × (I × I) => (1 / 9 : ℝ)) (μ.prod μ) :=
    integrable_const _
  have hi1 : Integrable (fun pq : (I × I) × (I × I) =>
      (4 / 3 : ℝ) * bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) (μ.prod μ) :=
    (Integrable.of_bound hb2x_m.aestronglyMeasurable 1 (ae_of_all _ fun pq => by
      rw [Real.norm_eq_abs]; exact abs_bernB2_le)).const_mul _
  have hi2 : Integrable (fun pq : (I × I) × (I × I) =>
      (4 / 3 : ℝ) * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) (μ.prod μ) :=
    (Integrable.of_bound hb2y_m.aestronglyMeasurable 1 (ae_of_all _ fun pq => by
      rw [Real.norm_eq_abs]; exact abs_bernB2_le)).const_mul _
  have hi3 : Integrable (fun pq : (I × I) × (I × I) =>
      16 * (bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|))
      (μ.prod μ) := by
    have htmp : Integrable (fun pq : (I × I) × (I × I) =>
        bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) (μ.prod μ) :=
      Integrable.of_bound (hb2x_m.mul hb2y_m).aestronglyMeasurable 1 (ae_of_all _ fun pq => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_bernB2_le (x := pq.1.1) (u := pq.2.1),
          abs_bernB2_le (x := pq.1.2) (u := pq.2.2),
          abs_nonneg (bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|),
          abs_nonneg (bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|)])
    exact htmp.const_mul _
  have hx0 : (∫ pq : (I × I) × (I × I), bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ (Integrable.of_bound hb2x_m.aestronglyMeasurable 1
      (ae_of_all _ fun pq => by rw [Real.norm_eq_abs]; exact abs_bernB2_le))]
    have hinner : ∀ p : I × I,
        (∫ q : I × I, bernB2 |(p.1 : ℝ) - (q.1 : ℝ)| ∂μ) = 0 := by
      intro p
      have hf : Measurable (fun x : I => bernB2 |(p.1 : ℝ) - (x : ℝ)|) :=
        measurable_bernB2_I measurable_const measurable_id
      rw [integral_copula_fst hX hf]
      have hcomm : (fun x : I => bernB2 |(p.1 : ℝ) - (x : ℝ)|) =
          fun x : I => bernB2 |(x : ℝ) - (p.1 : ℝ)| := by
        funext x; rw [abs_sub_comm]
      rw [hcomm, integral_bernB2_abs p.1]
    simp_rw [hinner]
    simp
  have hy0 : (∫ pq : (I × I) × (I × I), bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)| ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ (Integrable.of_bound hb2y_m.aestronglyMeasurable 1
      (ae_of_all _ fun pq => by rw [Real.norm_eq_abs]; exact abs_bernB2_le))]
    have hinner : ∀ p : I × I,
        (∫ q : I × I, bernB2 |(p.2 : ℝ) - (q.2 : ℝ)| ∂μ) = 0 := by
      intro p
      have hf : Measurable (fun y : I => bernB2 |(p.2 : ℝ) - (y : ℝ)|) :=
        measurable_bernB2_I measurable_const measurable_id
      rw [integral_copula_snd hY hf]
      have hcomm : (fun y : I => bernB2 |(p.2 : ℝ) - (y : ℝ)|) =
          fun y : I => bernB2 |(y : ℝ) - (p.2 : ℝ)| := by
        funext y; rw [abs_sub_comm]
      rw [hcomm, integral_bernB2_abs p.2]
    simp_rw [hinner]
    simp
  rw [integral_add (int_add' (int_add' hi0 hi1) hi2) hi3, integral_add (int_add' hi0 hi1) hi2,
    integral_add hi0 hi1, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, hx0, hy0,
    integral_bernB2_mul_bernB2 μ hX hY]
  ring

private theorem integral_partB_sq (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (∫ pq : (I × I) × (I × I), partB μ pq.1 pq.2 ^ 2 ∂(μ.prod μ)) =
      32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
      32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ) +
      32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 +
      32 * (∫ pq : (I × I) × (I × I),
        centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) *
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2) ∂(μ.prod μ)) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  let Φ := centeredCopulaDiscrepancy μ
  have hΦ_m : Measurable Φ := measurable_centeredCopulaDiscrepancy μ hX hY
  have hΦ_b : ∀ p : I × I, |Φ p| ≤ 1 := abs_centeredCopulaDiscrepancy_le μ hX hY
  have hΦ1_m : Measurable (fun pq : (I × I) × (I × I) => Φ pq.1) := hΦ_m.comp measurable_fst
  have hΦ2_m : Measurable (fun pq : (I × I) × (I × I) => Φ pq.2) := hΦ_m.comp measurable_snd
  have hΦ12_m : Measurable (fun pq : (I × I) × (I × I) => Φ (pq.1.1, pq.2.2)) :=
    hΦ_m.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hΦ21_m : Measurable (fun pq : (I × I) × (I × I) => Φ (pq.2.1, pq.1.2)) :=
    hΦ_m.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have mkInt : ∀ {f g : (I × I) × (I × I) → ℝ},
      Measurable f → Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      Integrable (fun x => f x * g x) (μ.prod μ) := by
    intro f g hf hg hfb hgb
    refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hfb x, hgb x, abs_nonneg (f x), abs_nonneg (g x)]
  have hI11 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.1 * Φ pq.1) (μ.prod μ) :=
    mkInt hΦ1_m hΦ1_m (fun pq => hΦ_b pq.1) (fun pq => hΦ_b pq.1)
  have hI22 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.2 * Φ pq.2) (μ.prod μ) :=
    mkInt hΦ2_m hΦ2_m (fun pq => hΦ_b pq.2) (fun pq => hΦ_b pq.2)
  have hIc1 : Integrable (fun pq : (I × I) × (I × I) =>
      Φ (pq.1.1, pq.2.2) * Φ (pq.1.1, pq.2.2)) (μ.prod μ) :=
    mkInt hΦ12_m hΦ12_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hIc2 : Integrable (fun pq : (I × I) × (I × I) =>
      Φ (pq.2.1, pq.1.2) * Φ (pq.2.1, pq.1.2)) (μ.prod μ) :=
    mkInt hΦ21_m hΦ21_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hI12 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.1 * Φ pq.2) (μ.prod μ) :=
    mkInt hΦ1_m hΦ2_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hIcc : Integrable (fun pq : (I × I) × (I × I) =>
      Φ (pq.1.1, pq.2.2) * Φ (pq.2.1, pq.1.2)) (μ.prod μ) :=
    mkInt hΦ12_m hΦ21_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hM1 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.1 * Φ (pq.1.1, pq.2.2)) (μ.prod μ) :=
    mkInt hΦ1_m hΦ12_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hM2 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.1 * Φ (pq.2.1, pq.1.2)) (μ.prod μ) :=
    mkInt hΦ1_m hΦ21_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hM3 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.2 * Φ (pq.1.1, pq.2.2)) (μ.prod μ) :=
    mkInt hΦ2_m hΦ12_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hM4 : Integrable (fun pq : (I × I) × (I × I) => Φ pq.2 * Φ (pq.2.1, pq.1.2)) (μ.prod μ) :=
    mkInt hΦ2_m hΦ21_m (fun pq => hΦ_b _) (fun pq => hΦ_b _)
  have hM1_0 : (∫ pq : (I × I) × (I × I), Φ pq.1 * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ hM1]
    have hinner : ∀ p : I × I, (∫ q : I × I, Φ p * Φ (p.1, q.2) ∂μ) = 0 := by
      intro p
      rw [integral_const_mul,
        integral_copula_snd hY (f := fun y : I => Φ (p.1, y))
          (hΦ_m.comp (measurable_const.prodMk measurable_id)),
        integral_centeredCopulaDiscrepancy_snd μ hX hY p.1, mul_zero]
    simp_rw [hinner]; simp
  have hM2_0 : (∫ pq : (I × I) × (I × I), Φ pq.1 * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ hM2]
    have hinner : ∀ p : I × I, (∫ q : I × I, Φ p * Φ (q.1, p.2) ∂μ) = 0 := by
      intro p
      rw [integral_const_mul,
        integral_copula_fst hX (f := fun x : I => Φ (x, p.2))
          (hΦ_m.comp (measurable_id.prodMk measurable_const)),
        integral_centeredCopulaDiscrepancy_fst μ hX hY p.2, mul_zero]
    simp_rw [hinner]; simp
  have hM3_0 : (∫ pq : (I × I) × (I × I), Φ pq.2 * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_prod_symm _ hM3]
    have hinner : ∀ q : I × I, (∫ p : I × I, Φ q * Φ (p.1, q.2) ∂μ) = 0 := by
      intro q
      rw [integral_const_mul,
        integral_copula_fst hX (f := fun x : I => Φ (x, q.2))
          (hΦ_m.comp (measurable_id.prodMk measurable_const)),
        integral_centeredCopulaDiscrepancy_fst μ hX hY q.2, mul_zero]
    simp_rw [hinner]; simp
  have hM4_0 : (∫ pq : (I × I) × (I × I), Φ pq.2 * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_prod_symm _ hM4]
    have hinner : ∀ q : I × I, (∫ p : I × I, Φ q * Φ (q.1, p.2) ∂μ) = 0 := by
      intro q
      rw [integral_const_mul,
        integral_copula_snd hY (f := fun y : I => Φ (q.1, y))
          (hΦ_m.comp (measurable_const.prodMk measurable_id)),
        integral_centeredCopulaDiscrepancy_snd μ hX hY q.1, mul_zero]
    simp_rw [hinner]; simp
  have hV11 : (∫ pq : (I × I) × (I × I), Φ pq.1 * Φ pq.1 ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂μ := by
    have h := integral_prod_mul (μ := μ) (ν := μ) (f := fun p => Φ p ^ 2) (g := fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h
    simpa only [sq] using h
  have hV22 : (∫ pq : (I × I) × (I × I), Φ pq.2 * Φ pq.2 ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂μ := by
    have h := integral_prod_mul (μ := μ) (ν := μ) (f := fun _ => (1 : ℝ)) (g := fun q => Φ q ^ 2)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h
    simpa only [sq] using h
  have hVc1 : (∫ pq : (I × I) × (I × I), Φ (pq.1.1, pq.2.2) * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform := by
    have h := integral_map (μ := μ.prod μ)
      (φ := fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2))
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)).aemeasurable
      (hΦ_m.pow_const 2).aestronglyMeasurable
    rw [copula_map_cross_eq_vol μ hX hY] at h
    simpa only [sq] using h.symm
  have hVc2 : (∫ pq : (I × I) × (I × I), Φ (pq.2.1, pq.1.2) * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform := by
    have h := integral_map (μ := μ.prod μ)
      (φ := fun pq : (I × I) × (I × I) => (pq.2.1, pq.1.2))
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)).aemeasurable
      (hΦ_m.pow_const 2).aestronglyMeasurable
    rw [copula_map_cross_swap_eq_vol μ hX hY] at h
    simpa only [sq] using h.symm
  have hV12 : (∫ pq : (I × I) × (I × I), Φ pq.1 * Φ pq.2 ∂(μ.prod μ)) =
      (∫ p : I × I, Φ p ∂μ) ^ 2 := by
    rw [integral_prod_mul (μ := μ) (ν := μ) (f := Φ) (g := Φ), sq]
  have hsgn_sq : ∀ a b : ℝ, sgnLt a b ^ 2 = 1 := fun a b => by
    unfold sgnLt; split_ifs <;> norm_num
  have hexpand : (fun pq : (I × I) × (I × I) => partB μ pq.1 pq.2 ^ 2) =
      fun pq => 16 * (((Φ pq.1 * Φ pq.1 + Φ pq.2 * Φ pq.2) +
        (Φ (pq.1.1, pq.2.2) * Φ (pq.1.1, pq.2.2) + Φ (pq.2.1, pq.1.2) * Φ (pq.2.1, pq.1.2))) +
        ((2 * (Φ pq.1 * Φ pq.2) + 2 * (Φ (pq.1.1, pq.2.2) * Φ (pq.2.1, pq.1.2))) -
        ((2 * (Φ pq.1 * Φ (pq.1.1, pq.2.2)) + 2 * (Φ pq.1 * Φ (pq.2.1, pq.1.2))) +
         (2 * (Φ pq.2 * Φ (pq.1.1, pq.2.2)) + 2 * (Φ pq.2 * Φ (pq.2.1, pq.1.2)))))) := by
    funext pq
    unfold partB
    dsimp only [Φ]
    have h1 := hsgn_sq (pq.1.1 : ℝ) (pq.2.1 : ℝ)
    have h2 := hsgn_sq (pq.1.2 : ℝ) (pq.2.2 : ℝ)
    calc
      (4 * sgnLt (pq.1.1 : ℝ) (pq.2.1 : ℝ) * sgnLt (pq.1.2 : ℝ) (pq.2.2 : ℝ) *
          (centeredCopulaDiscrepancy μ pq.1 + centeredCopulaDiscrepancy μ pq.2 -
            centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) -
            centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2))) ^ 2
          = 16 * (sgnLt (pq.1.1 : ℝ) (pq.2.1 : ℝ) ^ 2) * (sgnLt (pq.1.2 : ℝ) (pq.2.2 : ℝ) ^ 2) *
              (centeredCopulaDiscrepancy μ pq.1 + centeredCopulaDiscrepancy μ pq.2 -
                centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) -
                centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 := by ring
      _ = 16 * _ := by rw [h1, h2]; ring
  rw [hexpand, integral_const_mul]
  have hG1 := int_add' (int_add' hI11 hI22) (int_add' hIc1 hIc2)
  have hG2 := int_add' (int_mul' 2 hI12) (int_mul' 2 hIcc)
  have hG3 := int_add' (int_add' (int_mul' 2 hM1) (int_mul' 2 hM2))
    (int_add' (int_mul' 2 hM3) (int_mul' 2 hM4))
  rw [integral_add hG1 (int_sub' hG2 hG3), integral_add (int_add' hI11 hI22) (int_add' hIc1 hIc2),
    integral_add hI11 hI22, integral_add hIc1 hIc2,
    integral_sub hG2 hG3, integral_add (int_mul' 2 hI12) (int_mul' 2 hIcc),
    integral_add (int_add' (int_mul' 2 hM1) (int_mul' 2 hM2))
      (int_add' (int_mul' 2 hM3) (int_mul' 2 hM4)),
    integral_add (int_mul' 2 hM1) (int_mul' 2 hM2),
    integral_add (int_mul' 2 hM3) (int_mul' 2 hM4),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    hV11, hV22, hVc1, hVc2, hV12, hM1_0, hM2_0, hM3_0, hM4_0]
  ring

private theorem integral_partA_mul_partB (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    2 * (∫ pq : (I × I) × (I × I), partA pq.1 pq.2 * partB μ pq.1 pq.2 ∂(μ.prod μ)) =
      32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
      32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  let Φ := centeredCopulaDiscrepancy μ
  have hΦ_m : Measurable Φ := measurable_centeredCopulaDiscrepancy μ hX hY
  have hΦ_b : ∀ p : I × I, |Φ p| ≤ 1 := abs_centeredCopulaDiscrepancy_le μ hX hY
  let Kpq : (I × I) × (I × I) → ℝ := fun pq =>
    bernK1 (pq.1.1 : ℝ) (pq.2.1 : ℝ) * bernK1 (pq.1.2 : ℝ) (pq.2.2 : ℝ)
  have hKpq_m : Measurable Kpq :=
    (measurable_bernK1.comp
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)))).mul
    (measurable_bernK1.comp
      ((measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))))
  have hKpq_b : ∀ pq : (I × I) × (I × I), |Kpq pq| ≤ 1 := fun pq => by
    dsimp only [Kpq]; rw [abs_mul]
    nlinarith [abs_bernK1_le (x := pq.1.1) (u := pq.2.1), abs_bernK1_le (x := pq.1.2) (u := pq.2.2),
      abs_nonneg (bernK1 (pq.1.1 : ℝ) (pq.2.1 : ℝ)), abs_nonneg (bernK1 (pq.1.2 : ℝ) (pq.2.2 : ℝ))]
  have hae : (fun pq : (I × I) × (I × I) => 2 * (partA pq.1 pq.2 * partB μ pq.1 pq.2)) =ᵐ[μ.prod μ]
      fun pq => 32 * (Kpq pq * Φ pq.1 + Kpq pq * Φ pq.2 -
        Kpq pq * Φ (pq.1.1, pq.2.2) - Kpq pq * Φ (pq.2.1, pq.1.2)) := by
    filter_upwards [copula_prod_no_ties_ae μ hX hY] with pq hpq
    have hx' : (pq.1.1 : ℝ) ≠ (pq.2.1 : ℝ) := fun h => hpq.1 (Subtype.ext h)
    have hy' : (pq.1.2 : ℝ) ≠ (pq.2.2 : ℝ) := fun h => hpq.2 (Subtype.ext h)
    unfold partA partB
    dsimp only [Kpq, Φ]
    have h1 := bern_id1b hx'
    have h2 := bern_id1b hy'
    calc
      2 * ((1 - 2 * |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) * (1 - 2 * |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) *
          (4 * sgnLt (pq.1.1 : ℝ) (pq.2.1 : ℝ) * sgnLt (pq.1.2 : ℝ) (pq.2.2 : ℝ) *
            (centeredCopulaDiscrepancy μ pq.1 + centeredCopulaDiscrepancy μ pq.2 -
              centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) -
              centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2))))
          = 8 * ((1 - 2 * |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) * sgnLt (pq.1.1 : ℝ) (pq.2.1 : ℝ)) *
              ((1 - 2 * |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) * sgnLt (pq.1.2 : ℝ) (pq.2.2 : ℝ)) *
              (centeredCopulaDiscrepancy μ pq.1 + centeredCopulaDiscrepancy μ pq.2 -
                centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) -
                centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) := by ring
      _ = 8 * (2 * bernK1 (pq.1.1 : ℝ) (pq.2.1 : ℝ)) *
              (2 * bernK1 (pq.1.2 : ℝ) (pq.2.2 : ℝ)) * _ := by rw [h1, h2]
      _ = _ := by ring
  rw [← integral_const_mul, integral_congr_ae hae, integral_const_mul]
  have mkInt : ∀ {g : (I × I) × (I × I) → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      Integrable (fun pq => Kpq pq * g pq) (μ.prod μ) := by
    intro g hg hgb
    exact Integrable.of_bound (hKpq_m.mul hg).aestronglyMeasurable 1 (ae_of_all _ fun pq => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hKpq_b pq, hgb pq, abs_nonneg (Kpq pq), abs_nonneg (g pq)])
  have hi1 : Integrable (fun pq : (I × I) × (I × I) => Kpq pq * Φ pq.1) (μ.prod μ) :=
    mkInt (hΦ_m.comp measurable_fst) (fun pq => hΦ_b pq.1)
  have hi2 : Integrable (fun pq : (I × I) × (I × I) => Kpq pq * Φ pq.2) (μ.prod μ) :=
    mkInt (hΦ_m.comp measurable_snd) (fun pq => hΦ_b pq.2)
  have hi3 : Integrable (fun pq : (I × I) × (I × I) => Kpq pq * Φ (pq.1.1, pq.2.2)) (μ.prod μ) :=
    mkInt (hΦ_m.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))) (fun pq => hΦ_b _)
  have hi4 : Integrable (fun pq : (I × I) × (I × I) => Kpq pq * Φ (pq.2.1, pq.1.2)) (μ.prod μ) :=
    mkInt (hΦ_m.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))) (fun pq => hΦ_b _)
  rw [integral_sub (int_sub' (int_add' hi1 hi2) hi3) hi4, integral_sub (int_add' hi1 hi2) hi3,
    integral_add hi1 hi2]
  have hT1 : (∫ pq : (I × I) × (I × I), Kpq pq * Φ pq.1 ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂μ := by
    rw [integral_prod _ hi1]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [Kpq]
    rw [integral_mul_const, ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY p, sq]
  have hKpq_swap : (fun pq : (I × I) × (I × I) => Kpq pq) =ᵐ[μ.prod μ]
      fun pq => Kpq pq.swap := by
    filter_upwards [copula_prod_no_ties_ae μ hX hY] with pq hpq
    dsimp only [Kpq, Prod.swap]
    rw [bernK1_antisymm (fun h => hpq.1 (Subtype.ext h)),
      bernK1_antisymm (fun h => hpq.2 (Subtype.ext h))]
    ring
  have hT2 : (∫ pq : (I × I) × (I × I), Kpq pq * Φ pq.2 ∂(μ.prod μ)) =
      ∫ p : I × I, Φ p ^ 2 ∂μ := by
    have hsw : (∫ pq : (I × I) × (I × I), Kpq pq * Φ pq.2 ∂(μ.prod μ)) =
        ∫ pq : (I × I) × (I × I), Kpq pq.swap * Φ pq.swap.1 ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hKpq_swap] with pq hpq
      simp only [Prod.fst_swap, hpq]
    rw [hsw]
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    have hmap := integral_map (μ := μ.prod μ) (φ := Prod.swap) hmp.measurable.aemeasurable
      (hKpq_m.mul (hΦ_m.comp measurable_fst)).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans hT1
  let L : ℝ := -(∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ))
  have hT4 : -(∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) = L := by
    dsimp only [L]
    congr 1
    have hsw : (∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) =
        ∫ pq : (I × I) × (I × I), Kpq pq.swap * Φ (pq.swap.1.1, pq.swap.2.2) ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hKpq_swap] with pq hpq
      simp only [Prod.fst_swap, Prod.snd_swap, hpq]
    rw [hsw]
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    have hmap := integral_map (μ := μ.prod μ) (φ := Prod.swap) hmp.measurable.aemeasurable
      (hKpq_m.mul (hΦ_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  let μ3 : Measure (Fin 3 → I × I) := Measure.pi fun _ : Fin 3 => μ
  let Xf : Fin 3 → (Fin 3 → I × I) → ℝ := fun i v =>
    match i with
    | 0 => bernK1 (v 1).1 (v 0).1 * bernK1 (v 0).1 (v 2).1
    | 1 => bernK1 (v 2).1 (v 1).1 * bernK1 (v 1).1 (v 0).1
    | 2 => bernK1 (v 0).1 (v 2).1 * bernK1 (v 2).1 (v 1).1
  let Yf : Fin 3 → (Fin 3 → I × I) → ℝ := fun i v =>
    match i with
    | 0 => bernK1 (v 1).2 (v 0).2 * bernK1 (v 0).2 (v 2).2
    | 1 => bernK1 (v 2).2 (v 1).2 * bernK1 (v 1).2 (v 0).2
    | 2 => bernK1 (v 0).2 (v 2).2 * bernK1 (v 2).2 (v 1).2
  have hno_ties3 : ∀ᵐ v : Fin 3 → I × I ∂μ3,
      ∀ i j : Fin 3, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h => (h rfl).elim
    · have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 3 => μ) (X := fun _ => id)
        (fun _ => measurable_id.aemeasurable)
      have hpair : μ3.map (fun v : Fin 3 → I × I => (v i, v j)) = μ.prod μ := by
        have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1
          (hi.indepFun hij)
        simpa only [(measurePreserving_eval (fun _ : Fin 3 => μ) i).map_eq,
          (measurePreserving_eval (fun _ : Fin 3 => μ) j).map_eq] using hp
      have hS : MeasurableSet {pq : (I × I) × (I × I) | pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)).compl.inter
        (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd)).compl
      have hpre : μ3 {v | ¬ ((v i).1 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2)} = 0 := by
        have h1 := congrArg (fun m : Measure ((I × I) × (I × I)) =>
          m {pq | ¬ (pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2)}) hpair
        rw [Measure.map_apply
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS.compl] at h1
        exact h1.trans (measure_eq_zero_iff_ae_notMem.2 (by
          filter_upwards [copula_prod_no_ties_ae μ hX hY] with pq hpq
          simpa only [Set.mem_ofPred_eq, not_not] using hpq))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpre] with v hv _
      simpa only [Set.mem_ofPred_eq, not_not] using hv
  have hXf_m : ∀ i : Fin 3, Measurable (Xf i) := fun i => by
    fin_cases i <;>
      exact (measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
        (measurable_bernK1_I (by fun_prop) (by fun_prop))
  have hYf_m : ∀ i : Fin 3, Measurable (Yf i) := fun i => by
    fin_cases i <;>
      exact (measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
        (measurable_bernK1_I (by fun_prop) (by fun_prop))
  have hXf_b : ∀ (i : Fin 3) (v : Fin 3 → I × I), |Xf i v| ≤ 1 := fun i v => by
    fin_cases i <;> dsimp only [Xf] <;> rw [abs_mul] <;>
      nlinarith [abs_bernK1_le (x := (v 0).1) (u := (v 1).1),
        abs_bernK1_le (x := (v 1).1) (u := (v 0).1),
        abs_bernK1_le (x := (v 0).1) (u := (v 2).1),
        abs_bernK1_le (x := (v 2).1) (u := (v 0).1),
        abs_bernK1_le (x := (v 1).1) (u := (v 2).1),
        abs_bernK1_le (x := (v 2).1) (u := (v 1).1),
        abs_nonneg (bernK1 ((v 0).1 : ℝ) ((v 1).1 : ℝ)),
        abs_nonneg (bernK1 ((v 1).1 : ℝ) ((v 0).1 : ℝ)),
        abs_nonneg (bernK1 ((v 0).1 : ℝ) ((v 2).1 : ℝ)),
        abs_nonneg (bernK1 ((v 2).1 : ℝ) ((v 0).1 : ℝ)),
        abs_nonneg (bernK1 ((v 1).1 : ℝ) ((v 2).1 : ℝ)),
        abs_nonneg (bernK1 ((v 2).1 : ℝ) ((v 1).1 : ℝ))]
  have hYf_b : ∀ (i : Fin 3) (v : Fin 3 → I × I), |Yf i v| ≤ 1 := fun i v => by
    fin_cases i <;> dsimp only [Yf] <;> rw [abs_mul] <;>
      nlinarith [abs_bernK1_le (x := (v 0).2) (u := (v 1).2),
        abs_bernK1_le (x := (v 1).2) (u := (v 0).2),
        abs_bernK1_le (x := (v 0).2) (u := (v 2).2),
        abs_bernK1_le (x := (v 2).2) (u := (v 0).2),
        abs_bernK1_le (x := (v 1).2) (u := (v 2).2),
        abs_bernK1_le (x := (v 2).2) (u := (v 1).2),
        abs_nonneg (bernK1 ((v 0).2 : ℝ) ((v 1).2 : ℝ)),
        abs_nonneg (bernK1 ((v 1).2 : ℝ) ((v 0).2 : ℝ)),
        abs_nonneg (bernK1 ((v 0).2 : ℝ) ((v 2).2 : ℝ)),
        abs_nonneg (bernK1 ((v 2).2 : ℝ) ((v 0).2 : ℝ)),
        abs_nonneg (bernK1 ((v 1).2 : ℝ) ((v 2).2 : ℝ)),
        abs_nonneg (bernK1 ((v 2).2 : ℝ) ((v 1).2 : ℝ))]
  have hXY_int : ∀ i j : Fin 3, Integrable (fun v : Fin 3 → I × I => Xf i v * Yf j v) μ3 :=
    fun i j => Integrable.of_bound ((hXf_m i).mul (hYf_m j)).aestronglyMeasurable 1
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hXf_b i v, hYf_b j v, abs_nonneg (Xf i v), abs_nonneg (Yf j v)])
  have hmp3 : MeasurePreserving (fun v : Fin 3 → I × I => ((v 0, v 1), v 2)) μ3
      ((μ.prod μ).prod μ) := by
    let e3 : (Fin 3 → I × I) ≃ᵐ ((I × I) × (I × I)) × (I × I) :=
      { toFun := fun v => ((v 0, v 1), v 2)
        invFun := fun t => ![t.1.1, t.1.2, t.2]
        left_inv := fun v => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, c⟩ => rfl
        measurable_toFun :=
          ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2)
        measurable_invFun := by
          refine Measurable.of_eval fun i => ?_
          fin_cases i
          · exact measurable_fst.comp measurable_fst
          · exact measurable_snd.comp measurable_fst
          · exact measurable_snd }
    have hsymm : MeasurePreserving e3.symm ((μ.prod μ).prod μ) μ3 := by
      refine ⟨e3.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
      rw [e3.symm.map_apply]
      have hpre : e3.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
        ext ⟨⟨a, b⟩, c⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩
        · rintro ⟨⟨h0, h1⟩, h2⟩ i; fin_cases i <;> assumption
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
    exact hsymm.symm e3.symm
  have h00 : (∫ v : Fin 3 → I × I, Xf 0 v * Yf 0 v ∂μ3) = ∫ p : I × I, Φ p ^ 2 ∂μ := by
    let G : ((I × I) × (I × I)) × (I × I) → ℝ := fun t =>
      (bernK1 (t.1.1.1 : ℝ) (t.1.2.1 : ℝ) * bernK1 (t.1.1.2 : ℝ) (t.1.2.2 : ℝ)) *
        (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ) * bernK1 (t.1.1.2 : ℝ) (t.2.2 : ℝ))
    have hG_m : Measurable G :=
      ((measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
        (measurable_bernK1_I (by fun_prop) (by fun_prop))).mul
      ((measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
        (measurable_bernK1_I (by fun_prop) (by fun_prop)))
    have hG_int : Integrable G ((μ.prod μ).prod μ) :=
      Integrable.of_bound hG_m.aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; simp only [G, abs_mul]
        have b1 := abs_bernK1_le (x := t.1.1.1) (u := t.1.2.1)
        have b2 := abs_bernK1_le (x := t.1.1.2) (u := t.1.2.2)
        have b3 := abs_bernK1_le (x := t.1.1.1) (u := t.2.1)
        have b4 := abs_bernK1_le (x := t.1.1.2) (u := t.2.2)
        have p1 : |bernK1 (t.1.1.1 : ℝ) (t.1.2.1 : ℝ)| *
            |bernK1 (t.1.1.2 : ℝ) (t.1.2.2 : ℝ)| ≤ 1 := by
          nlinarith [abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.1.2.1 : ℝ)),
            abs_nonneg (bernK1 (t.1.1.2 : ℝ) (t.1.2.2 : ℝ))]
        have p2 : |bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)| *
            |bernK1 (t.1.1.2 : ℝ) (t.2.2 : ℝ)| ≤ 1 := by
          nlinarith [abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)),
            abs_nonneg (bernK1 (t.1.1.2 : ℝ) (t.2.2 : ℝ))]
        nlinarith [mul_nonneg (abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.1.2.1 : ℝ)))
            (abs_nonneg (bernK1 (t.1.1.2 : ℝ) (t.1.2.2 : ℝ))),
          mul_nonneg (abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)))
            (abs_nonneg (bernK1 (t.1.1.2 : ℝ) (t.2.2 : ℝ)))])
    have hae0 : (fun v : Fin 3 → I × I => Xf 0 v * Yf 0 v) =ᵐ[μ3] fun v => G ((v 0, v 1), v 2) := by
      filter_upwards [hno_ties3] with v hv
      have h01 := hv 0 1 (by decide)
      dsimp only [Xf, Yf, G]
      rw [bernK1_antisymm (fun h => h01.1 (Subtype.ext h.symm)),
        bernK1_antisymm (fun h => h01.2 (Subtype.ext h.symm))]
      ring
    rw [integral_congr_ae hae0]
    have hmap := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => ((v 0, v 1), v 2))
      hmp3.measurable.aemeasurable hG_m.aestronglyMeasurable
    rw [hmp3.map_eq] at hmap
    rw [← hmap, integral_prod G hG_int]
    have hinner : ∀ pq : (I × I) × (I × I), (∫ p3 : I × I, G (pq, p3) ∂μ) = Kpq pq * Φ pq.1 := by
      intro pq
      dsimp only [G, Kpq]
      rw [integral_const_mul, ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY pq.1]
    simp_rw [hinner]
    exact hT1
  have h01 : (∫ v : Fin 3 → I × I, Xf 0 v * Yf 1 v ∂μ3) = L := by
    let G : ((I × I) × (I × I)) × (I × I) → ℝ := fun t =>
      -(Kpq t.1 * (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ) * bernK1 (t.1.2.2 : ℝ) (t.2.2 : ℝ)))
    have hG_m : Measurable G :=
      ((hKpq_m.comp measurable_fst).mul
        ((measurable_bernK1_I (by fun_prop) (by fun_prop)).mul
          (measurable_bernK1_I (by fun_prop) (by fun_prop)))).neg
    have hG_int : Integrable G ((μ.prod μ).prod μ) :=
      Integrable.of_bound hG_m.aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; simp only [G, abs_neg, abs_mul]
        have b0 := hKpq_b t.1
        have b3 := abs_bernK1_le (x := t.1.1.1) (u := t.2.1)
        have b4 := abs_bernK1_le (x := t.1.2.2) (u := t.2.2)
        have p2 : |bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)| *
            |bernK1 (t.1.2.2 : ℝ) (t.2.2 : ℝ)| ≤ 1 := by
          nlinarith [abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)),
            abs_nonneg (bernK1 (t.1.2.2 : ℝ) (t.2.2 : ℝ))]
        nlinarith [abs_nonneg (Kpq t.1),
          mul_nonneg (abs_nonneg (bernK1 (t.1.1.1 : ℝ) (t.2.1 : ℝ)))
            (abs_nonneg (bernK1 (t.1.2.2 : ℝ) (t.2.2 : ℝ)))])
    have hae01 : (fun v : Fin 3 → I × I => Xf 0 v * Yf 1 v) =ᵐ[μ3]
        fun v => G ((v 0, v 1), v 2) := by
      filter_upwards [hno_ties3] with v hv
      have h01 := hv 0 1 (by decide)
      have h12 := hv 1 2 (by decide)
      dsimp only [Xf, Yf, G, Kpq]
      rw [bernK1_antisymm (fun h => h01.1 (Subtype.ext h.symm)),
        bernK1_antisymm (fun h => h12.2 (Subtype.ext h.symm)),
        bernK1_antisymm (fun h => h01.2 (Subtype.ext h.symm))]
      ring
    rw [integral_congr_ae hae01]
    have hmap := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => ((v 0, v 1), v 2))
      hmp3.measurable.aemeasurable hG_m.aestronglyMeasurable
    rw [hmp3.map_eq] at hmap
    rw [← hmap, integral_prod G hG_int]
    have hinner : ∀ pq : (I × I) × (I × I),
        (∫ p3 : I × I, G (pq, p3) ∂μ) = -(Kpq pq * Φ (pq.1.1, pq.2.2)) := by
      intro pq
      dsimp only [G]
      rw [integral_neg, integral_const_mul,
        ← centeredCopulaDiscrepancy_eq_integral_bernK1 μ hX hY (pq.1.1, pq.2.2)]
    simp_rw [hinner]
    rw [integral_neg]
  have hperm_XY : ∀ (e : Equiv.Perm (Fin 3)) (i j : Fin 3),
      (∫ v : Fin 3 → I × I, Xf (e i) v * Yf (e j) v ∂μ3) =
        ∫ v : Fin 3 → I × I, Xf i v * Yf j v ∂μ3 := by
    intro e i j
    have hmp_e := measurePreserving_perm_pi μ e
    have hmap := integral_map (μ := μ3) (φ := fun v => v ∘ e)
      hmp_e.measurable.aemeasurable ((hXf_m i).mul (hYf_m j)).aestronglyMeasurable
    rw [hmp_e.map_eq] at hmap
    dsimp only [Pi.mul_apply] at hmap
    rw [hmap]
    refine integral_congr_ae ?_
    filter_upwards [hno_ties3] with v hv
    have hx_rel : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
        bernK1 (v a).1 (v b).1 * bernK1 (v b).1 (v c).1 =
          bernK1 (v c).1 (v b).1 * bernK1 (v b).1 (v a).1 := by
      intro a b c hab hbc _
      rw [bernK1_antisymm (fun h => (hv a b hab).1 (Subtype.ext h)),
        bernK1_antisymm (fun h => (hv b c hbc).1 (Subtype.ext h))]
      ring
    have hy_rel : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
        bernK1 (v a).2 (v b).2 * bernK1 (v b).2 (v c).2 =
          bernK1 (v c).2 (v b).2 * bernK1 (v b).2 (v a).2 := by
      intro a b c hab hbc _
      rw [bernK1_antisymm (fun h => (hv a b hab).2 (Subtype.ext h)),
        bernK1_antisymm (fun h => (hv b c hbc).2 (Subtype.ext h))]
      ring
    have hXother : ∀ (k a b : Fin 3), a ≠ k → b ≠ k → a ≠ b →
        Xf k v = bernK1 (v a).1 (v k).1 * bernK1 (v k).1 (v b).1 := by
      intro k a b hak hbk hab
      fin_cases k <;> fin_cases a <;> fin_cases b <;>
        first
        | exact (hak rfl).elim
        | exact (hbk rfl).elim
        | exact (hab rfl).elim
        | rfl
        | (dsimp only [Xf]; exact hx_rel _ _ _ (by decide) (by decide) (by decide))
    have hYother : ∀ (k a b : Fin 3), a ≠ k → b ≠ k → a ≠ b →
        Yf k v = bernK1 (v a).2 (v k).2 * bernK1 (v k).2 (v b).2 := by
      intro k a b hak hbk hab
      fin_cases k <;> fin_cases a <;> fin_cases b <;>
        first
        | exact (hak rfl).elim
        | exact (hbk rfl).elim
        | exact (hab rfl).elim
        | rfl
        | (dsimp only [Yf]; exact hy_rel _ _ _ (by decide) (by decide) (by decide))
    have hXeq : ∀ k : Fin 3, Xf k (v ∘ e) = Xf (e k) v := by
      intro k
      fin_cases k
      · exact (hXother (e 0) (e 1) (e 2) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
      · exact (hXother (e 1) (e 2) (e 0) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
      · exact (hXother (e 2) (e 0) (e 1) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
    have hYeq : ∀ k : Fin 3, Yf k (v ∘ e) = Yf (e k) v := by
      intro k
      fin_cases k
      · exact (hYother (e 0) (e 1) (e 2) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
      · exact (hYother (e 1) (e 2) (e 0) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
      · exact (hYother (e 2) (e 0) (e 1) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))).symm
    rw [hXeq i, hYeq j]
  have hdiag : ∀ i : Fin 3, (∫ v : Fin 3 → I × I, Xf i v * Yf i v ∂μ3) =
      ∫ p : I × I, Φ p ^ 2 ∂μ := by
    intro i
    have h := hperm_XY (Equiv.swap (0 : Fin 3) i) 0 0
    simp only [Equiv.swap_apply_left] at h
    exact h.trans h00
  have hoff : ∀ i j : Fin 3, i ≠ j → (∫ v : Fin 3 → I × I, Xf i v * Yf j v ∂μ3) = L := by
    intro i j hij
    obtain ⟨e, he0, he1⟩ : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · exact ⟨Equiv.refl _, rfl, rfl⟩
      · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    have h := hperm_XY e 0 1
    rw [he0, he1] at h
    exact h.trans h01
  have hlhs3 : (∫ v : Fin 3 → I × I,
      (Xf 0 v + Xf 1 v + Xf 2 v) * (Yf 0 v + Yf 1 v + Yf 2 v) ∂μ3) =
      3 * (∫ p : I × I, Φ p ^ 2 ∂μ) + 6 * L := by
    have hsum : (fun v : Fin 3 → I × I =>
        (Xf 0 v + Xf 1 v + Xf 2 v) * (Yf 0 v + Yf 1 v + Yf 2 v)) =
        fun v => ∑ i : Fin 3, ∑ j : Fin 3, Xf i v * Yf j v := by
      funext v
      simp only [Fin.sum_univ_three]
      ring
    rw [hsum, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hXY_int i j]
    simp_rw [integral_finsetSum _ fun j _ => hXY_int _ j]
    simp only [Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2,
      hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
      hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide)]
    ring
  have hrhs3 : (∫ v : Fin 3 → I × I,
      (Xf 0 v + Xf 1 v + Xf 2 v) * (Yf 0 v + Yf 1 v + Yf 2 v) ∂μ3) =
      3 * (∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform) := by
    let Bx : Fin 3 → (Fin 3 → I × I) → ℝ := fun k v =>
      match k with
      | 0 => bernB2 |((v 0).1 : ℝ) - ((v 1).1 : ℝ)|
      | 1 => bernB2 |((v 1).1 : ℝ) - ((v 2).1 : ℝ)|
      | 2 => bernB2 |((v 2).1 : ℝ) - ((v 0).1 : ℝ)|
    let By : Fin 3 → (Fin 3 → I × I) → ℝ := fun k v =>
      match k with
      | 0 => bernB2 |((v 0).2 : ℝ) - ((v 1).2 : ℝ)|
      | 1 => bernB2 |((v 1).2 : ℝ) - ((v 2).2 : ℝ)|
      | 2 => bernB2 |((v 2).2 : ℝ) - ((v 0).2 : ℝ)|
    have hae_b2 : (fun v : Fin 3 → I × I =>
        (Xf 0 v + Xf 1 v + Xf 2 v) * (Yf 0 v + Yf 1 v + Yf 2 v)) =ᵐ[μ3]
        fun v => (1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, Bx i v * By j v := by
      filter_upwards [hno_ties3] with v hv
      have hx01 : ((v 0).1 : ℝ) ≠ ((v 1).1 : ℝ) := fun h => (hv 0 1 (by decide)).1 (Subtype.ext h)
      have hx12 : ((v 1).1 : ℝ) ≠ ((v 2).1 : ℝ) := fun h => (hv 1 2 (by decide)).1 (Subtype.ext h)
      have hx20 : ((v 2).1 : ℝ) ≠ ((v 0).1 : ℝ) := fun h => (hv 2 0 (by decide)).1 (Subtype.ext h)
      have hy01 : ((v 0).2 : ℝ) ≠ ((v 1).2 : ℝ) := fun h => (hv 0 1 (by decide)).2 (Subtype.ext h)
      have hy12 : ((v 1).2 : ℝ) ≠ ((v 2).2 : ℝ) := fun h => (hv 1 2 (by decide)).2 (Subtype.ext h)
      have hy20 : ((v 2).2 : ℝ) ≠ ((v 0).2 : ℝ) := fun h => (hv 2 0 (by decide)).2 (Subtype.ext h)
      have h1x := bern_id1d hx01.symm hx20.symm hx12.symm
      have h1y := bern_id1d hy01.symm hy20.symm hy12.symm
      have hXsum : Xf 0 v + Xf 1 v + Xf 2 v = -(1 / 2) * (Bx 0 v + Bx 1 v + Bx 2 v) := by
        dsimp only [Xf, Bx]
        rw [abs_sub_comm ((v 1).1 : ℝ) ((v 0).1 : ℝ),
          abs_sub_comm ((v 0).1 : ℝ) ((v 2).1 : ℝ),
          abs_sub_comm ((v 2).1 : ℝ) ((v 1).1 : ℝ)] at h1x
        linarith
      have hYsum : Yf 0 v + Yf 1 v + Yf 2 v = -(1 / 2) * (By 0 v + By 1 v + By 2 v) := by
        dsimp only [Yf, By]
        rw [abs_sub_comm ((v 1).2 : ℝ) ((v 0).2 : ℝ),
          abs_sub_comm ((v 0).2 : ℝ) ((v 2).2 : ℝ),
          abs_sub_comm ((v 2).2 : ℝ) ((v 1).2 : ℝ)] at h1y
        linarith
      rw [hXsum, hYsum]
      simp only [Fin.sum_univ_three]
      ring
    have hBx_m : ∀ i : Fin 3, Measurable (Bx i) := fun i => by
      fin_cases i <;> exact measurable_bernB2_I (by fun_prop) (by fun_prop)
    have hBy_m : ∀ j : Fin 3, Measurable (By j) := fun j => by
      fin_cases j <;> exact measurable_bernB2_I (by fun_prop) (by fun_prop)
    have hB_int : ∀ i j : Fin 3, Integrable (fun v : Fin 3 → I × I => Bx i v * By j v) μ3 :=
      fun i j => Integrable.of_bound ((hBx_m i).mul (hBy_m j)).aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          fin_cases i <;> fin_cases j <;> dsimp only [Bx, By] <;>
            nlinarith [abs_bernB2_le (x := (v 0).1) (u := (v 1).1),
              abs_bernB2_le (x := (v 1).1) (u := (v 2).1),
              abs_bernB2_le (x := (v 2).1) (u := (v 0).1),
              abs_bernB2_le (x := (v 0).2) (u := (v 1).2),
              abs_bernB2_le (x := (v 1).2) (u := (v 2).2),
              abs_bernB2_le (x := (v 2).2) (u := (v 0).2),
              abs_nonneg (bernB2 |((v 0).1 : ℝ) - ((v 1).1 : ℝ)|),
              abs_nonneg (bernB2 |((v 1).1 : ℝ) - ((v 2).1 : ℝ)|),
              abs_nonneg (bernB2 |((v 2).1 : ℝ) - ((v 0).1 : ℝ)|),
              abs_nonneg (bernB2 |((v 0).2 : ℝ) - ((v 1).2 : ℝ)|),
              abs_nonneg (bernB2 |((v 1).2 : ℝ) - ((v 2).2 : ℝ)|),
              abs_nonneg (bernB2 |((v 2).2 : ℝ) - ((v 0).2 : ℝ)|)])
    have hpair_map : ∀ a b : Fin 3, a ≠ b →
        μ3.map (fun v : Fin 3 → I × I => (v a, v b)) = μ.prod μ := by
      intro a b hab
      have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 3 => μ) (X := fun _ => id)
        (fun _ => measurable_id.aemeasurable)
      have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_apply a).aemeasurable (measurable_pi_apply b).aemeasurable).1
        (hi.indepFun hab)
      simpa only [(measurePreserving_eval (fun _ : Fin 3 => μ) a).map_eq,
        (measurePreserving_eval (fun _ : Fin 3 => μ) b).map_eq] using hp
    have hB_match : ∀ i : Fin 3,
        (∫ v : Fin 3 → I × I, Bx i v * By i v ∂μ3) =
          4 * (∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform) := by
      intro i
      have hB2_m : Measurable (fun pq : (I × I) × (I × I) =>
          bernB2 |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| * bernB2 |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) :=
        (measurable_bernB2_I (by fun_prop) (by fun_prop)).mul
          (measurable_bernB2_I (by fun_prop) (by fun_prop))
      fin_cases i
      · have h := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => (v 0, v 1))
          ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
          hB2_m.aestronglyMeasurable
        rw [hpair_map 0 1 (by decide), integral_bernB2_mul_bernB2 μ hX hY] at h
        exact h.symm
      · have h := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => (v 1, v 2))
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)).aemeasurable
          hB2_m.aestronglyMeasurable
        rw [hpair_map 1 2 (by decide), integral_bernB2_mul_bernB2 μ hX hY] at h
        exact h.symm
      · have h := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => (v 2, v 0))
          ((measurable_pi_apply 2).prodMk (measurable_pi_apply 0)).aemeasurable
          hB2_m.aestronglyMeasurable
        rw [hpair_map 2 0 (by decide), integral_bernB2_mul_bernB2 μ hX hY] at h
        exact h.symm
    have hB_mismatch_gen : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
        (∫ v : Fin 3 → I × I,
          bernB2 |((v a).1 : ℝ) - ((v b).1 : ℝ)| *
            bernB2 |((v b).2 : ℝ) - ((v c).2 : ℝ)| ∂μ3) = 0 := by
      intro a b c hab hbc hca
      let e : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective ![b, c, a] (Finite.injective_iff_bijective.1 (by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact (hbc hij).elim
          · exact (hab hij.symm).elim
          · exact (hbc hij.symm).elim
          · rfl
          · exact (hca hij).elim
          · exact (hab hij).elim
          · exact (hca hij.symm).elim
          · rfl))
      have hmp_e := measurePreserving_perm_pi μ e
      let H : ((I × I) × (I × I)) × (I × I) → ℝ := fun t =>
        bernB2 |(t.2.1 : ℝ) - (t.1.1.1 : ℝ)| * bernB2 |(t.1.1.2 : ℝ) - (t.1.2.2 : ℝ)|
      have hH_m : Measurable H :=
        (measurable_bernB2_I (by fun_prop) (by fun_prop)).mul
          (measurable_bernB2_I (by fun_prop) (by fun_prop))
      have hH_int : Integrable H ((μ.prod μ).prod μ) :=
        Integrable.of_bound hH_m.aestronglyMeasurable 1 (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_bernB2_le (x := t.2.1) (u := t.1.1.1),
            abs_bernB2_le (x := t.1.1.2) (u := t.1.2.2),
            abs_nonneg (bernB2 |(t.2.1 : ℝ) - (t.1.1.1 : ℝ)|),
            abs_nonneg (bernB2 |(t.1.1.2 : ℝ) - (t.1.2.2 : ℝ)|)])
      have hcomp_mp : MeasurePreserving (fun v : Fin 3 → I × I => ((v b, v c), v a)) μ3
          ((μ.prod μ).prod μ) := by
        have : (fun v : Fin 3 → I × I => ((v b, v c), v a)) =
            (fun w : Fin 3 → I × I => ((w 0, w 1), w 2)) ∘ (fun v => v ∘ e) := by
          funext v; simp [e]
        rw [this]
        exact hmp3.comp hmp_e
      have hmap := integral_map (μ := μ3) (φ := fun v : Fin 3 → I × I => ((v b, v c), v a))
        hcomp_mp.measurable.aemeasurable hH_m.aestronglyMeasurable
      rw [hcomp_mp.map_eq] at hmap
      change (∫ v : Fin 3 → I × I, H ((v b, v c), v a) ∂μ3) = 0
      rw [← hmap, integral_prod H hH_int]
      have hinner : ∀ bc : (I × I) × (I × I), (∫ pa : I × I, H (bc, pa) ∂μ) = 0 := by
        intro bc
        dsimp only [H]
        have hf : Measurable (fun x : I => bernB2 |(x : ℝ) - (bc.1.1 : ℝ)|) :=
          measurable_bernB2_I measurable_id measurable_const
        rw [integral_mul_const, integral_copula_fst hX hf,
          integral_bernB2_abs bc.1.1, zero_mul]
      simp_rw [hinner]; simp
    have hB_mismatch : ∀ i j : Fin 3, i ≠ j →
        (∫ v : Fin 3 → I × I, Bx i v * By j v ∂μ3) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · exact hB_mismatch_gen 0 1 2 (by decide) (by decide) (by decide)
      · have hcomm : (fun v : Fin 3 → I × I => Bx 0 v * By 2 v) =
            fun v => bernB2 |((v 1).1 : ℝ) - ((v 0).1 : ℝ)| *
              bernB2 |((v 0).2 : ℝ) - ((v 2).2 : ℝ)| := by
          funext v; dsimp only [Bx, By]; rw [abs_sub_comm ((v 0).1 : ℝ), abs_sub_comm ((v 2).2 : ℝ)]
        rw [hcomm]
        exact hB_mismatch_gen 1 0 2 (by decide) (by decide) (by decide)
      · have hcomm : (fun v : Fin 3 → I × I => Bx 1 v * By 0 v) =
            fun v => bernB2 |((v 2).1 : ℝ) - ((v 1).1 : ℝ)| *
              bernB2 |((v 1).2 : ℝ) - ((v 0).2 : ℝ)| := by
          funext v; dsimp only [Bx, By]; rw [abs_sub_comm ((v 1).1 : ℝ), abs_sub_comm ((v 0).2 : ℝ)]
        rw [hcomm]
        exact hB_mismatch_gen 2 1 0 (by decide) (by decide) (by decide)
      · exact hB_mismatch_gen 1 2 0 (by decide) (by decide) (by decide)
      · exact hB_mismatch_gen 2 0 1 (by decide) (by decide) (by decide)
      · have hcomm : (fun v : Fin 3 → I × I => Bx 2 v * By 1 v) =
            fun v => bernB2 |((v 0).1 : ℝ) - ((v 2).1 : ℝ)| *
              bernB2 |((v 2).2 : ℝ) - ((v 1).2 : ℝ)| := by
          funext v; dsimp only [Bx, By]; rw [abs_sub_comm ((v 2).1 : ℝ), abs_sub_comm ((v 1).2 : ℝ)]
        rw [hcomm]
        exact hB_mismatch_gen 0 2 1 (by decide) (by decide) (by decide)
    rw [integral_congr_ae hae_b2, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hB_int i j]
    simp_rw [integral_finsetSum _ fun j _ => hB_int _ j]
    simp only [Fin.sum_univ_three, hB_match 0, hB_match 1, hB_match 2,
      hB_mismatch 0 1 (by decide), hB_mismatch 0 2 (by decide), hB_mismatch 1 0 (by decide),
      hB_mismatch 1 2 (by decide), hB_mismatch 2 0 (by decide), hB_mismatch 2 1 (by decide)]
    ring
  have hL_eq : L = (1 / 2 : ℝ) * (∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform) -
      (1 / 2 : ℝ) * (∫ p : I × I, Φ p ^ 2 ∂μ) := by
    linarith [hlhs3, hrhs3]
  have hT3 : -(∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ)) = L := rfl
  have hcomb :
      (∫ pq : (I × I) × (I × I), Kpq pq * Φ pq.1 ∂(μ.prod μ)) +
      (∫ pq : (I × I) × (I × I), Kpq pq * Φ pq.2 ∂(μ.prod μ)) -
      (∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.1.1, pq.2.2) ∂(μ.prod μ)) -
      (∫ pq : (I × I) × (I × I), Kpq pq * Φ (pq.2.1, pq.1.2) ∂(μ.prod μ)) =
      (∫ p : I × I, Φ p ^ 2 ∂μ) + (∫ p : I × I, Φ p ^ 2 ∂unitSquareUniform) := by
    rw [hT1, hT2]
    linarith [hT3, hT4, hL_eq]
  rw [hcomb]
  ring

private theorem isOpenPosMeasure_unitInterval' :
    Measure.IsOpenPosMeasure (volume : Measure I) where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x.val hxU
    let lo : ℝ := max 0 (x.val - r / 2)
    let hi : ℝ := min 1 (x.val + r / 2)
    have hlt : lo < hi := by
      have hx0 : (0 : ℝ) ≤ x.val := x.property.1
      have hx1 : x.val ≤ 1 := x.property.2
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      constructor <;> constructor <;> linarith
    have hsub : Set.Ioo lo hi ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set I) := by
      intro y hy
      have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact (le_max_left 0 (x.val - r / 2)).trans hy.1.le
        · exact hy.2.le.trans (min_le_left 1 (x.val + r / 2))
      have hyV : y ∈ V := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : x.val - r / 2 < y := (le_max_right 0 (x.val - r / 2)).trans_lt hy.1
        have h2 : y < x.val + r / 2 := hy.2.trans_le (min_le_right 1 (x.val + r / 2))
        constructor <;> linarith
      exact ⟨⟨y, hyI⟩, hyV, rfl⟩
    rw [unitInterval.volume_apply]
    have hpos : 0 < (volume : Measure ℝ) (Set.Ioo lo hi) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)
    exact (hpos.trans_le (measure_mono hsub)).ne'

theorem orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform
    (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    orderOnlyFourEventStat μ = 16 * orderOnlyTwoValuedStat μ ∧
    orderOnlyFourEventStat μ =
      96 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
        64 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ) +
        32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 +
        16 * (∫ pq : (I × I) × (I × I),
          (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
            centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ)) ∧
    0 ≤ orderOnlyFourEventStat μ ∧
    (orderOnlyFourEventStat μ = 0 ↔ μ = unitSquareUniform) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have : IsProbabilityMeasure unitSquareUniform := isProb_unitSquareUniform
  have h16 : orderOnlyFourEventStat μ = 16 * orderOnlyTwoValuedStat μ :=
    orderOnlyFourEventStat_eq_sixteen_mul_twoValued μ
  have hΦ_m : Measurable (centeredCopulaDiscrepancy μ) :=
    measurable_centeredCopulaDiscrepancy μ hX hY
  have hΦ_b : ∀ p : I × I, |centeredCopulaDiscrepancy μ p| ≤ 1 :=
    abs_centeredCopulaDiscrepancy_le μ hX hY
  have hA_m : Measurable (fun pq : (I × I) × (I × I) => partA pq.1 pq.2) := by
    unfold partA
    have ha1 : Measurable (fun pq : (I × I) × (I × I) => |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) :=
      continuous_abs.measurable.comp ((measurable_subtypeVal.comp (by fun_prop)).sub
        (measurable_subtypeVal.comp (by fun_prop)))
    have ha2 : Measurable (fun pq : (I × I) × (I × I) => |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) :=
      continuous_abs.measurable.comp ((measurable_subtypeVal.comp (by fun_prop)).sub
        (measurable_subtypeVal.comp (by fun_prop)))
    exact (measurable_const.sub (measurable_const.mul ha1)).mul
      (measurable_const.sub (measurable_const.mul ha2))
  have hA_b : ∀ pq : (I × I) × (I × I), |partA pq.1 pq.2| ≤ 1 := fun pq => by
    unfold partA
    have h1 : abs (1 - 2 * |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|) ≤ 1 := by
      rw [abs_le]
      have ha0 : 0 ≤ |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| := abs_nonneg _
      have ha1 : |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [pq.1.1.property.1, pq.1.1.property.2, pq.2.1.property.1, pq.2.1.property.2]
      constructor <;> linarith
    have h2 : abs (1 - 2 * |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|) ≤ 1 := by
      rw [abs_le]
      have ha0 : 0 ≤ |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)| := abs_nonneg _
      have ha1 : |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [pq.1.2.property.1, pq.1.2.property.2, pq.2.2.property.1, pq.2.2.property.2]
      constructor <;> linarith
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - 2 * |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)|),
      abs_nonneg (1 - 2 * |(pq.1.2 : ℝ) - (pq.2.2 : ℝ)|)]
  have hB_m : Measurable (fun pq : (I × I) × (I × I) => partB μ pq.1 pq.2) := by
    unfold partB sgnLt
    have hs1 : Measurable (fun pq : (I × I) × (I × I) =>
        if (pq.1.1 : ℝ) < (pq.2.1 : ℝ) then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_lt
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst))
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)))
        measurable_const measurable_const
    have hs2 : Measurable (fun pq : (I × I) × (I × I) =>
        if (pq.1.2 : ℝ) < (pq.2.2 : ℝ) then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_lt
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
        measurable_const measurable_const
    exact ((measurable_const.mul hs1).mul hs2).mul
      ((((hΦ_m.comp measurable_fst).add (hΦ_m.comp measurable_snd)).sub
        (hΦ_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))).sub
        (hΦ_m.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))))
  have hB_b : ∀ pq : (I × I) × (I × I), |partB μ pq.1 pq.2| ≤ 16 := fun pq => by
    unfold partB sgnLt
    have h1 : |centeredCopulaDiscrepancy μ pq.1 + centeredCopulaDiscrepancy μ pq.2 -
        centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) -
        centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)| ≤ 4 := by
      have b1 := abs_le.1 (hΦ_b pq.1)
      have b2 := abs_le.1 (hΦ_b pq.2)
      have b3 := abs_le.1 (hΦ_b (pq.1.1, pq.2.2))
      have b4 := abs_le.1 (hΦ_b (pq.2.1, pq.1.2))
      rw [abs_le]; constructor <;> linarith
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    split_ifs <;> simp only [abs_neg, abs_one, mul_one] <;> linarith
  have hA2_int : Integrable (fun pq : (I × I) × (I × I) => partA pq.1 pq.2 ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hA_m.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun pq => by
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [hA_b pq, abs_nonneg (partA pq.1 pq.2)])
  have hAB_int : Integrable
      (fun pq : (I × I) × (I × I) => 2 * (partA pq.1 pq.2 * partB μ pq.1 pq.2))
      (μ.prod μ) :=
    Integrable.of_bound (measurable_const.mul (hA_m.mul hB_m)).aestronglyMeasurable 32
      (ae_of_all _ fun pq => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [hA_b pq, hB_b pq, abs_nonneg (partA pq.1 pq.2), abs_nonneg (partB μ pq.1 pq.2)])
  have hB2_int : Integrable (fun pq : (I × I) × (I × I) => partB μ pq.1 pq.2 ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hB_m.pow_const 2).aestronglyMeasurable 256 (ae_of_all _ fun pq => by
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [hB_b pq, abs_nonneg (partB μ pq.1 pq.2)])
  have htz2_sq : (∫ pq : (I × I) × (I × I), tz2 μ pq.1 pq.2 ^ 2 ∂(μ.prod μ)) =
      (∫ pq : (I × I) × (I × I), partA pq.1 pq.2 ^ 2 ∂(μ.prod μ)) +
      2 * (∫ pq : (I × I) × (I × I), partA pq.1 pq.2 * partB μ pq.1 pq.2 ∂(μ.prod μ)) +
      (∫ pq : (I × I) × (I × I), partB μ pq.1 pq.2 ^ 2 ∂(μ.prod μ)) := by
    have hae : (fun pq : (I × I) × (I × I) => tz2 μ pq.1 pq.2 ^ 2) =ᵐ[μ.prod μ]
        fun pq => partA pq.1 pq.2 ^ 2 + 2 * (partA pq.1 pq.2 * partB μ pq.1 pq.2) +
          partB μ pq.1 pq.2 ^ 2 := by
      filter_upwards [copula_prod_no_ties_ae μ hX hY] with pq hpq
      rw [tz2_eq_partA_add_partB μ hX hY hpq.1 hpq.2]
      ring
    rw [integral_congr_ae hae, integral_add (int_add' hA2_int hAB_int) hB2_int,
      integral_add hA2_int hAB_int, integral_const_mul]
  have hcross_sq : (∫ pq : (I × I) × (I × I),
        (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ)) =
      2 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
      2 * (∫ pq : (I × I) × (I × I),
        centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) *
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2) ∂(μ.prod μ)) := by
    have hΦ12_m : Measurable (fun pq : (I × I) × (I × I) =>
        centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2)) :=
      hΦ_m.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hΦ21_m : Measurable (fun pq : (I × I) × (I × I) =>
        centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) :=
      hΦ_m.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have h1 : Integrable (fun pq : (I × I) × (I × I) =>
        centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hΦ12_m.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun pq => by
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [hΦ_b (pq.1.1, pq.2.2),
          abs_nonneg (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2))])
    have h2 : Integrable (fun pq : (I × I) × (I × I) =>
        centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2) ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hΦ21_m.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun pq => by
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [hΦ_b (pq.2.1, pq.1.2),
          abs_nonneg (centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2))])
    have h3 : Integrable (fun pq : (I × I) × (I × I) =>
        2 * (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) *
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2))) (μ.prod μ) :=
      Integrable.of_bound (measurable_const.mul (hΦ12_m.mul hΦ21_m)).aestronglyMeasurable 2
        (ae_of_all _ fun pq => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [hΦ_b (pq.1.1, pq.2.2), hΦ_b (pq.2.1, pq.1.2),
            abs_nonneg (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2)),
            abs_nonneg (centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2))])
    have hexp : (fun pq : (I × I) × (I × I) =>
        (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2) =
        fun pq => centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) ^ 2 +
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2) ^ 2 +
          2 * (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) *
            centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) := by
      funext pq; ring
    have hV1 : (∫ pq : (I × I) × (I × I), centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) ^ 2
          ∂(μ.prod μ)) = ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform := by
      have h := integral_map (μ := μ.prod μ)
        (φ := fun pq : (I × I) × (I × I) => (pq.1.1, pq.2.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)).aemeasurable
        (hΦ_m.pow_const 2).aestronglyMeasurable
      rw [copula_map_cross_eq_vol μ hX hY] at h
      exact h.symm
    have hV2 : (∫ pq : (I × I) × (I × I), centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2) ^ 2
          ∂(μ.prod μ)) = ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform := by
      have h := integral_map (μ := μ.prod μ)
        (φ := fun pq : (I × I) × (I × I) => (pq.2.1, pq.1.2))
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)).aemeasurable
        (hΦ_m.pow_const 2).aestronglyMeasurable
      rw [copula_map_cross_swap_eq_vol μ hX hY] at h
      exact h.symm
    rw [hexp, integral_add (int_add' h1 h2) h3, integral_add h1 h2, integral_const_mul, hV1, hV2]
    ring
  have hsos : orderOnlyFourEventStat μ =
      96 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
        64 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ) +
        32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 +
        16 * (∫ pq : (I × I) × (I × I),
          (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
            centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ)) := by
    have hstep1 := orderOnlyFourEventStat_eq_integral_tz2_sq μ
    have hA := integral_partA_sq μ hX hY
    have hB := integral_partB_sq μ hX hY
    have hAB := integral_partA_mul_partB μ hX hY
    linarith [hstep1, htz2_sq, hA, hB, hAB, hcross_sq]
  have hnn : 0 ≤ orderOnlyFourEventStat μ := by
    rw [hsos]
    have t1 : 0 ≤ ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform :=
      integral_nonneg fun _ => sq_nonneg _
    have t2 : 0 ≤ ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have t3 : 0 ≤ (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 := sq_nonneg _
    have t4 : 0 ≤ ∫ pq : (I × I) × (I × I),
        (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith
  refine ⟨h16, hsos, hnn, ?_⟩
  constructor
  · intro hzero
    rw [hsos] at hzero
    have t1 : 0 ≤ ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform :=
      integral_nonneg fun _ => sq_nonneg _
    have t2 : 0 ≤ ∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have t3 : 0 ≤ (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 := sq_nonneg _
    have t4 : 0 ≤ ∫ pq : (I × I) × (I × I),
        (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
          centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ) :=
      integral_nonneg fun _ => sq_nonneg _
    have hvol0 : (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) = 0 := by
      linarith
    have hcont : Continuous (fun p : I × I => centeredCopulaDiscrepancy μ p ^ 2) :=
      (continuous_centeredCopulaDiscrepancy μ hX hY).pow 2
    have hint : Integrable (fun p : I × I => centeredCopulaDiscrepancy μ p ^ 2) unitSquareUniform :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae : (fun p : I × I => centeredCopulaDiscrepancy μ p ^ 2) =ᵐ[unitSquareUniform] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint).1 hvol0
    have : Measure.IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_unitInterval'
    have : Measure.IsOpenPosMeasure unitSquareUniform := by
      rw [unitSquareUniform, Measure.volume_eq_prod]
      infer_instance
    have hΦ0 : ∀ p : I × I, centeredCopulaDiscrepancy μ p = 0 := by
      have hfun : (fun p : I × I => centeredCopulaDiscrepancy μ p ^ 2) = 0 :=
        Measure.eq_of_ae_eq hae hcont continuous_const
      intro p
      exact sq_eq_zero_iff.1 (congrFun hfun p)
    have hD_y0 : ∀ x : I, copulaDiscrepancy μ (x, (0 : I)) = 0 := by
      intro x
      unfold copulaDiscrepancy jointCDF
      have hle : μ.real (Set.Iic x ×ˢ Set.Iic (0 : I)) ≤ 0 := by
        calc
          μ.real (Set.Iic x ×ˢ Set.Iic (0 : I))
              ≤ μ.real (Prod.snd ⁻¹' Set.Iic (0 : I)) :=
                measureReal_mono fun p hp => hp.2
          _ = (μ.map Prod.snd).real (Set.Iic (0 : I)) :=
                (map_measureReal_apply measurable_snd measurableSet_Iic).symm
          _ = (volume : Measure I).real (Set.Iic (0 : I)) := by rw [hY]
          _ = 0 := by rw [measureReal_def, unitInterval.volume_Iic]; simp
      have heq0 : μ.real (Set.Iic x ×ˢ Set.Iic (0 : I)) = 0 :=
        le_antisymm hle measureReal_nonneg
      rw [heq0]
      simp
    have hD_x0 : ∀ y : I, copulaDiscrepancy μ ((0 : I), y) = 0 := by
      intro y
      unfold copulaDiscrepancy jointCDF
      have hle : μ.real (Set.Iic (0 : I) ×ˢ Set.Iic y) ≤ 0 := by
        calc
          μ.real (Set.Iic (0 : I) ×ˢ Set.Iic y)
              ≤ μ.real (Prod.fst ⁻¹' Set.Iic (0 : I)) :=
                measureReal_mono fun p hp => hp.1
          _ = (μ.map Prod.fst).real (Set.Iic (0 : I)) :=
                (map_measureReal_apply measurable_fst measurableSet_Iic).symm
          _ = (volume : Measure I).real (Set.Iic (0 : I)) := by rw [hX]
          _ = 0 := by rw [measureReal_def, unitInterval.volume_Iic]; simp
      have heq0 : μ.real (Set.Iic (0 : I) ×ˢ Set.Iic y) = 0 :=
        le_antisymm hle measureReal_nonneg
      rw [heq0]
      simp
    have hD0 : ∀ p : I × I, jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ) = 0 := by
      intro p
      have h1 := hΦ0 p
      have h2 := hΦ0 (p.1, (0 : I))
      have h3 := hΦ0 ((0 : I), p.2)
      have h4 := hΦ0 ((0 : I), (0 : I))
      unfold centeredCopulaDiscrepancy at h1 h2 h3 h4
      have hy0 := hD_y0 p.1
      have hx0 := hD_x0 p.2
      have h00 := hD_y0 (0 : I)
      change copulaDiscrepancy μ p = 0
      linarith
    have hdia := fourEventStat_eq_integral_and_zero_iff_uniform μ hX hY
    have hstat0 : fourEventStat μ = 0 := by
      rw [hdia.1]
      simp [hD0]
    exact hdia.2.2.1 hstat0
  · intro hvol
    rw [hsos, hvol]
    have hD0 : ∀ p : I × I, copulaDiscrepancy unitSquareUniform p = 0 := by
      intro p
      unfold copulaDiscrepancy jointCDF unitSquareUniform
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
        unitInterval.volume_Iic, unitInterval.volume_Iic,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal p.1.property.1,
        ENNReal.toReal_ofReal p.2.property.1, sub_self]
    have hΦ0 : ∀ p : I × I, centeredCopulaDiscrepancy unitSquareUniform p = 0 := by
      intro p
      unfold centeredCopulaDiscrepancy
      simp [hD0]
    simp [hΦ0]

private theorem continuous_cdf_of_noAtoms' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NoAtoms μ] : Continuous (ProbabilityTheory.cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(ProbabilityTheory.monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim]
  rw [(ProbabilityTheory.cdf μ).rightLim_eq x]
  have hsing : (ProbabilityTheory.cdf μ).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    by_contra h
    exact NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h))
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
  exact le_antisymm ((ProbabilityTheory.monotone_cdf μ).leftLim_le le_rfl) hsing

private theorem cdf_preimage_Iic_measure' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NoAtoms μ] (t : I) :
    μ {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val} = ENNReal.ofReal t.val := by
  rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
  · have huniv : {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ht1]
      exact ProbabilityTheory.cdf_le_one μ x
    rw [huniv, measure_univ, ht1, ENNReal.ofReal_one]
  · let S : Set ℝ := {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val}
    by_cases hSne : S.Nonempty
    · have hS_bdd : BddAbove S := by
        have hlt := (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds ht1)
        obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 hlt
        refine ⟨B, fun x hx => ?_⟩
        by_contra hlt_Bx
        exact not_lt.2 hx (hB x (le_of_not_ge hlt_Bx))
      let s : ℝ := sSup S
      have hS_closed : IsClosed S :=
        isClosed_Iic.preimage (continuous_cdf_of_noAtoms' (μ := μ))
      have hs_mem : s ∈ S := hS_closed.csSup_mem hSne hS_bdd
      have hs_eq : ProbabilityTheory.cdf μ s = t.val := by
        refine le_antisymm hs_mem ?_
        by_contra hlt_st
        have hnhds : ∀ᶠ y in nhds s, ProbabilityTheory.cdf μ y < t.val :=
          (continuous_cdf_of_noAtoms' (μ := μ)).continuousAt.eventually
            (Iio_mem_nhds (lt_of_not_ge hlt_st))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
        have hmem : s + δ / 2 ∈ S := by
          have hd : dist (s + δ / 2) s < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
            linarith
          exact le_of_lt (hball hd)
        linarith [le_csSup hS_bdd hmem]
      have hS_eq : S = Set.Iic s := by
        ext x
        exact ⟨fun hx => le_csSup hS_bdd hx,
          fun hxs => (ProbabilityTheory.monotone_cdf μ hxs).trans hs_mem⟩
      change μ S = ENNReal.ofReal t.val
      rw [hS_eq, ← ProbabilityTheory.ofReal_cdf μ s, hs_eq]
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hSne
      have ht0 : t.val = 0 := by
        refine le_antisymm ?_ t.property.1
        by_contra htpos
        have hlt := (ProbabilityTheory.tendsto_cdf_atBot μ).eventually
          (Iio_mem_nhds (lt_of_not_ge htpos))
        obtain ⟨A, hA⟩ := Filter.eventually_atBot.1 hlt
        exact hSne ⟨A, le_of_lt (hA A le_rfl)⟩
      change μ S = ENNReal.ofReal t.val
      rw [hS_empty, measure_empty, ht0, ENNReal.ofReal_zero]

private theorem map_cdf_eq_volume' {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ] :
    μ.map (fun x : ℝ => (⟨ProbabilityTheory.cdf μ x,
        ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩ : I)) =
      (volume : Measure I) := by
  let r : ℝ → I := fun x =>
    ⟨ProbabilityTheory.cdf μ x, ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  have hr : Measurable r :=
    ((continuous_cdf_of_noAtoms' (μ := μ)).subtype_mk _).measurable
  have : IsProbabilityMeasure (μ.map r) :=
    ⟨by rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hr measurableSet_Iic, unitInterval.volume_Iic]
  exact cdf_preimage_Iic_measure' t

private theorem continuous_rankMap' (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    Continuous (rankMap ν) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 : Continuous (fun p : ℝ × ℝ => ProbabilityTheory.cdf (ν.map Prod.fst) p.1) :=
    (continuous_cdf_of_noAtoms' (μ := ν.map Prod.fst)).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => ProbabilityTheory.cdf (ν.map Prod.snd) p.2) :=
    (continuous_cdf_of_noAtoms' (μ := ν.map Prod.snd)).comp continuous_snd
  exact (h1.subtype_mk _).prodMk (h2.subtype_mk _)

private theorem rankLaw_marginals' (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    (rankLaw ν).map Prod.fst = (volume : Measure I) ∧
    (rankLaw ν).map Prod.snd = (volume : Measure I) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hr : Measurable (rankMap ν) := (continuous_rankMap' ν).measurable
  have hrx : Measurable (fun x : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.fst) x,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) :=
    ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.fst)).subtype_mk _).measurable
  have hry : Measurable (fun y : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.snd) y,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) :=
    ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.snd)).subtype_mk _).measurable
  constructor
  · rw [rankLaw, Measure.map_map measurable_fst hr]
    change ν.map ((fun x : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.fst) x,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) ∘ Prod.fst) =
      (volume : Measure I)
    rw [← Measure.map_map hrx measurable_fst]
    exact map_cdf_eq_volume'
  · rw [rankLaw, Measure.map_map measurable_snd hr]
    change ν.map ((fun y : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.snd) y,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) ∘ Prod.snd) =
      (volume : Measure I)
    rw [← Measure.map_map hry measurable_snd]
    exact map_cdf_eq_volume'

private theorem cdf_tie_null' {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ] :
    (μ.prod μ) {p : ℝ × ℝ | ProbabilityTheory.cdf μ p.1 = ProbabilityTheory.cdf μ p.2} = 0 := by
  let r : ℝ → I := fun x =>
    ⟨ProbabilityTheory.cdf μ x, ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  have hr : Measurable r :=
    ((continuous_cdf_of_noAtoms' (μ := μ)).subtype_mk _).measurable
  have hpre : {p : ℝ × ℝ | ProbabilityTheory.cdf μ p.1 = ProbabilityTheory.cdf μ p.2} =
      Prod.map r r ⁻¹' {q : I × I | q.1 = q.2} := by
    ext ⟨x, y⟩; simp [r, Subtype.ext_iff]
  have hdiag : MeasurableSet {q : I × I | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [hpre, ← Measure.map_apply (hr.prodMap hr) hdiag,
    ← Measure.map_prod_map μ μ hr hr, map_cdf_eq_volume', ← Measure.volume_eq_prod]
  exact MyrheimMeyerTwoDimensional.coordinate_diagonal_null

private theorem pi_pair_map' {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => ν).map (fun v => (v i, v j)) = ν.prod ν := by
  have hi := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n => ν) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1
      (hi.indepFun hij)
  simpa only [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq] using hp

private theorem pi_fin4_no_cdf_ties_ae' (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    ∀ᵐ v : Fin 4 → ℝ × ℝ ∂(Measure.pi fun _ : Fin 4 => ν),
      ∀ i j : Fin 4, i ≠ j →
        ProbabilityTheory.cdf (ν.map Prod.fst) (v i).1 ≠
          ProbabilityTheory.cdf (ν.map Prod.fst) (v j).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v i).2 ≠
          ProbabilityTheory.cdf (ν.map Prod.snd) (v j).2 := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · subst hij; exact ae_of_all _ fun _ h => (h rfl).elim
  · have hpair := pi_pair_map' ν i j hij
    have hmapX : (Measure.pi fun _ : Fin 4 => ν).map (fun v => ((v i).1, (v j).1)) =
        (ν.map Prod.fst).prod (ν.map Prod.fst) := by
      have hcomp : (fun v : Fin 4 → ℝ × ℝ => ((v i).1, (v j).1)) =
          Prod.map Prod.fst Prod.fst ∘ (fun v => (v i, v j)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_fst)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hpair,
        ← Measure.map_prod_map ν ν measurable_fst measurable_fst]
    have hmapY : (Measure.pi fun _ : Fin 4 => ν).map (fun v => ((v i).2, (v j).2)) =
        (ν.map Prod.snd).prod (ν.map Prod.snd) := by
      have hcomp : (fun v : Fin 4 → ℝ × ℝ => ((v i).2, (v j).2)) =
          Prod.map Prod.snd Prod.snd ∘ (fun v => (v i, v j)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_snd.prodMap measurable_snd)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hpair,
        ← Measure.map_prod_map ν ν measurable_snd measurable_snd]
    have hmeasX : MeasurableSet {p : ℝ × ℝ |
        ProbabilityTheory.cdf (ν.map Prod.fst) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) p.2} :=
      measurableSet_eq_fun
        ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.fst)).measurable.comp measurable_fst)
        ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.fst)).measurable.comp measurable_snd)
    have hmeasY : MeasurableSet {p : ℝ × ℝ |
        ProbabilityTheory.cdf (ν.map Prod.snd) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.snd) p.2} :=
      measurableSet_eq_fun
        ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.snd)).measurable.comp measurable_fst)
        ((continuous_cdf_of_noAtoms' (μ := ν.map Prod.snd)).measurable.comp measurable_snd)
    have hfX : Measurable (fun v : Fin 4 → ℝ × ℝ => ((v i).1, (v j).1)) :=
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j))
    have hfY : Measurable (fun v : Fin 4 → ℝ × ℝ => ((v i).2, (v j).2)) :=
      (measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_snd.comp (measurable_pi_apply j))
    have hnullX : (Measure.pi fun _ : Fin 4 => ν)
        {v | ProbabilityTheory.cdf (ν.map Prod.fst) (v i).1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) (v j).1} = 0 := by
      have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m {p |
        ProbabilityTheory.cdf (ν.map Prod.fst) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) p.2}) hmapX
      rw [Measure.map_apply hfX hmeasX, cdf_tie_null'] at h1
      exact h1
    have hnullY : (Measure.pi fun _ : Fin 4 => ν)
        {v | ProbabilityTheory.cdf (ν.map Prod.snd) (v i).2 =
          ProbabilityTheory.cdf (ν.map Prod.snd) (v j).2} = 0 := by
      have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m {p |
        ProbabilityTheory.cdf (ν.map Prod.snd) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.snd) p.2}) hmapY
      rw [Measure.map_apply hfY hmeasY, cdf_tie_null'] at h1
      exact h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnullX,
      measure_eq_zero_iff_ae_notMem.1 hnullY] with v hvX hvY _
    exact ⟨hvX, hvY⟩

private theorem le_iff_monotone_le_of_ne' {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (hne : f a ≠ f b) : a ≤ b ↔ f a ≤ f b := by
  constructor
  · exact fun h => hf h
  · intro hle
    by_contra hlt
    exact hne (le_antisymm hle (hf (le_of_not_ge hlt)))

theorem orderOnly_fourEvent_atomless_marginals_zero_iff_indep
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    orderOnlyFourEventStat ν = orderOnlyFourEventStat (rankLaw ν) ∧
    orderOnlyFourEventStat ν = 16 * orderOnlyTwoValuedStat ν ∧
    0 ≤ orderOnlyFourEventStat ν ∧
    (orderOnlyFourEventStat ν = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) := by
  have h16 := orderOnlyFourEventStat_eq_sixteen_mul_twoValued ν
  have hmarg := rankLaw_marginals' ν
  have hr : Measurable (rankMap ν) := (continuous_rankMap' ν).measurable
  have : IsProbabilityMeasure (rankLaw ν) := isProb_of_map_fst hmarg.1
  have hpi : (Measure.pi fun _ : Fin 4 => ν).map (fun v j => rankMap ν (v j)) =
      Measure.pi fun _ : Fin 4 => rankLaw ν :=
    Measure.pi_map_pi (fun _ => hr.aemeasurable)
  have hmap_meas : Measurable (fun (v : Fin 4 → ℝ × ℝ) (j : Fin 4) => rankMap ν (v j)) :=
    Measurable.of_eval fun j => hr.comp (measurable_pi_apply j)
  have hmonoX : Monotone (ProbabilityTheory.cdf (ν.map Prod.fst)) :=
    ProbabilityTheory.monotone_cdf _
  have hmonoY : Monotone (ProbabilityTheory.cdf (ν.map Prod.snd)) :=
    ProbabilityTheory.monotone_cdf _
  have hrank_eq : orderOnlyFourEventStat ν = orderOnlyFourEventStat (rankLaw ν) := by
    unfold orderOnlyFourEventStat
    rw [← hpi, integral_map hmap_meas.aemeasurable measurable_orderCycleScore.aestronglyMeasurable]
    refine (integral_congr_ae ?_).symm
    filter_upwards [pi_fin4_no_cdf_ties_ae' ν] with v hv
    have hcomp_eq : ∀ i j : Fin 4, i ≠ j →
        compSign (rankMap ν (v i)) (rankMap ν (v j)) = compSign (v i) (v j) := by
      intro i j hij
      have hne := hv i j hij
      have h1 : (rankMap ν (v i)).1 ≤ (rankMap ν (v j)).1 ↔ (v i).1 ≤ (v j).1 :=
        (le_iff_monotone_le_of_ne' hmonoX hne.1).symm
      have h2 : (rankMap ν (v i)).2 ≤ (rankMap ν (v j)).2 ↔ (v i).2 ≤ (v j).2 :=
        (le_iff_monotone_le_of_ne' hmonoY hne.2).symm
      have h3 : (rankMap ν (v j)).1 ≤ (rankMap ν (v i)).1 ↔ (v j).1 ≤ (v i).1 :=
        (le_iff_monotone_le_of_ne' hmonoX hne.1.symm).symm
      have h4 : (rankMap ν (v j)).2 ≤ (rankMap ν (v i)).2 ↔ (v j).2 ≤ (v i).2 :=
        (le_iff_monotone_le_of_ne' hmonoY hne.2.symm).symm
      by_cases hc : causalComparable (v i) (v j)
      · have hc' : causalComparable (rankMap ν (v i)) (rankMap ν (v j)) := by
          unfold causalComparable at hc ⊢; rwa [h1, h2, h3, h4]
        simp only [compSign, hc, hc', ↓reduceIte]
      · have hc' : ¬ causalComparable (rankMap ν (v i)) (rankMap ν (v j)) := by
          intro h; apply hc; unfold causalComparable at h ⊢; rwa [h1, h2, h3, h4] at h
        simp only [compSign, hc, hc', ↓reduceIte]
    unfold orderCycleScore
    rw [hcomp_eq 0 1 (by decide), hcomp_eq 1 2 (by decide),
      hcomp_eq 2 3 (by decide), hcomp_eq 3 0 (by decide)]
  have hT1 := orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform (rankLaw ν) hmarg.1 hmarg.2
  have hD1 := fourEventStat_eq_integral_and_zero_iff_uniform (rankLaw ν) hmarg.1 hmarg.2
  have hD2 := fourEventStat_atomless_zero_iff_indep ν
  refine ⟨hrank_eq, h16, by rw [hrank_eq]; exact hT1.2.2.1, ?_⟩
  rw [hrank_eq, hT1.2.2.2]
  exact hD1.2.2.symm.trans hD2.2.2.1

private def graphChain3Int (g : Fin 4 → Fin 4 → Bool) (a b c : Fin 4) : ℤ :=
  if g a b && g b c && g a c then 1 else 0

private def graphAnti3Int (g : Fin 4 → Fin 4 → Bool) (a b c : Fin 4) : ℤ :=
  if !g a b && !g b c && !g a c then 1 else 0

private def graph2143Int (g : Fin 4 → Fin 4 → Bool) : ℤ :=
  if decide (∀ i : Fin 4, graphDegNat g i = 2) then 1 else 0

private def graph3412Int (g : Fin 4 → Fin 4 → Bool) : ℤ :=
  if decide (∀ i : Fin 4, graphDegNat g i = 1) then 1 else 0

private def graphFence4Int (g : Fin 4 → Fin 4 → Bool) : ℤ :=
  if decide ((Finset.univ.filter fun i : Fin 4 => graphDegNat g i = 1).card = 2 ∧
    (Finset.univ.filter fun i : Fin 4 => graphDegNat g i = 2).card = 2) then 1 else 0

private theorem graph_sixPattern_int (b01 b02 b03 b12 b13 b23 : Bool) :
    let g := graphAdj b01 b02 b03 b12 b13 b23
    8 * (perm4Tuples.map fun t => graphChain3Int g t.1 t.2.1 t.2.2.1).sum +
      8 * (perm4Tuples.map fun t => graphAnti3Int g t.1 t.2.1 t.2.2.1).sum +
      192 * graph2143Int g + 192 * graph3412Int g + 96 * graphFence4Int g - 88 =
    (if graphParityBool g then 32 else -16) +
      3 * (perm4Tuples.map fun t =>
        graphSignInt g t.1 t.2.1 * graphSignInt g t.2.2.1 t.2.2.2).sum := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> decide

private theorem measurableSet_patternChain3 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternChain3 (α := α)) := by
  have hpi : ∀ i : Fin 3, Measurable (fun v : Fin 3 → α × α => v i) :=
    fun i => measurable_pi_apply i
  exact (measurableSet_causalComparable (hpi 0) (hpi 1)).inter
    ((measurableSet_causalComparable (hpi 1) (hpi 2)).inter
      (measurableSet_causalComparable (hpi 0) (hpi 2)))

private theorem measurableSet_patternAntichain3 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternAntichain3 (α := α)) := by
  have hpi : ∀ i : Fin 3, Measurable (fun v : Fin 3 → α × α => v i) :=
    fun i => measurable_pi_apply i
  exact (measurableSet_causalComparable (hpi 0) (hpi 1)).compl.inter
    ((measurableSet_causalComparable (hpi 1) (hpi 2)).compl.inter
      (measurableSet_causalComparable (hpi 0) (hpi 2)).compl)

private theorem measurableSet_pattern2143 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (pattern2143 (α := α)) := by
  have heq : pattern2143 (α := α) = ⋂ i : Fin 4, {v : Fin 4 → α × α | compDegree v i = 2} := by
    ext v; simp [pattern2143]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (measurable_compDegree i) measurable_const

private theorem measurableSet_pattern3412 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (pattern3412 (α := α)) := by
  have heq : pattern3412 (α := α) = ⋂ i : Fin 4, {v : Fin 4 → α × α | compDegree v i = 1} := by
    ext v; simp [pattern3412]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (measurable_compDegree i) measurable_const

private theorem measurableSet_patternFence4 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternFence4 (α := α)) := by
  have hm1 : Measurable (fun v : Fin 4 → α × α =>
      (Finset.univ.filter fun i : Fin 4 => compDegree v i = 1).card) := by
    have heq : (fun v : Fin 4 → α × α =>
        (Finset.univ.filter fun i : Fin 4 => compDegree v i = 1).card) =
        fun v => ∑ i : Fin 4, if compDegree v i = 1 then (1 : ℕ) else 0 := by
      funext v; rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_fun_sum Finset.univ fun i _ =>
      Measurable.ite (measurableSet_eq_fun (measurable_compDegree i) measurable_const)
        measurable_const measurable_const
  have hm2 : Measurable (fun v : Fin 4 → α × α =>
      (Finset.univ.filter fun i : Fin 4 => compDegree v i = 2).card) := by
    have heq : (fun v : Fin 4 → α × α =>
        (Finset.univ.filter fun i : Fin 4 => compDegree v i = 2).card) =
        fun v => ∑ i : Fin 4, if compDegree v i = 2 then (1 : ℕ) else 0 := by
      funext v; rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_fun_sum Finset.univ fun i _ =>
      Measurable.ite (measurableSet_eq_fun (measurable_compDegree i) measurable_const)
        measurable_const measurable_const
  exact (measurableSet_eq_fun hm1 measurable_const).inter
    (measurableSet_eq_fun hm2 measurable_const)

private theorem sixPatternStat_identity {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure (α × α)) [IsProbabilityMeasure μ] :
    sixPatternStat μ - 11 / 24 =
      (3 / 16 : ℝ) * orderOnlyFourEventStat μ + (3 / 8 : ℝ) * kendallTau μ ^ 2 := by
  let P4 := Measure.pi fun _ : Fin 4 => μ
  let P3 := Measure.pi fun _ : Fin 3 => μ
  let proj3 : (Fin 4 → α × α) → (Fin 3 → α × α) := fun v i => v i.castSucc
  have hproj3_mp : MeasurePreserving proj3 P4 P3 := by
    have hm : Measurable proj3 := Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : proj3 ⁻¹' Set.univ.pi s =
        Set.univ.pi (![s 0, s 1, s 2, Set.univ] : Fin 4 → Set (α × α)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj3]
      constructor
      · intro h i
        fin_cases i
        · exact h 0
        · exact h 1
        · exact h 2
        · trivial
      · intro h i
        fin_cases i
        · exact h 0
        · exact h 1
        · exact h 2
    rw [hpre, Measure.pi_pi, Fin.prod_univ_four, Fin.prod_univ_three]
    simp [measure_univ]
  have hpair4_mp : MeasurePreserving (fun v : Fin 4 → α × α => ((v 0, v 1), (v 2, v 3))) P4
      ((μ.prod μ).prod (μ.prod μ)) := by
    let e : (Fin 4 → α × α) ≃ᵐ ((α × α) × (α × α)) × ((α × α) × (α × α)) :=
      { toFun := fun v => ((v 0, v 1), (v 2, v 3))
        invFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2]
        left_inv := fun v => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
        measurable_toFun :=
          ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
            ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
        measurable_invFun := by
          refine Measurable.of_eval fun i => ?_
          fin_cases i
          · exact measurable_fst.comp measurable_fst
          · exact measurable_snd.comp measurable_fst
          · exact measurable_fst.comp measurable_snd
          · exact measurable_snd.comp measurable_snd }
    have hsymm : MeasurePreserving e.symm ((μ.prod μ).prod (μ.prod μ)) P4 := by
      refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
      rw [e.symm.map_apply]
      have hpre : e.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h; exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩
        · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i; fin_cases i <;> assumption
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
      ring
    exact hsymm.symm e.symm
  let fC3 : (Fin 4 → α × α) → ℝ := fun v =>
    (patternChain3 (α := α)).indicator (fun _ => (1 : ℝ)) (proj3 v)
  let fA3 : (Fin 4 → α × α) → ℝ := fun v =>
    (patternAntichain3 (α := α)).indicator (fun _ => (1 : ℝ)) (proj3 v)
  let f2143 : (Fin 4 → α × α) → ℝ := (pattern2143 (α := α)).indicator (fun _ => (1 : ℝ))
  let f3412 : (Fin 4 → α × α) → ℝ := (pattern3412 (α := α)).indicator (fun _ => (1 : ℝ))
  let fFence : (Fin 4 → α × α) → ℝ := (patternFence4 (α := α)).indicator (fun _ => (1 : ℝ))
  let fMatch : (Fin 4 → α × α) → ℝ := fun v => compSign (v 0) (v 1) * compSign (v 2) (v 3)
  have hfC3_m : Measurable fC3 :=
    (measurable_const.indicator measurableSet_patternChain3).comp hproj3_mp.measurable
  have hfA3_m : Measurable fA3 :=
    (measurable_const.indicator measurableSet_patternAntichain3).comp hproj3_mp.measurable
  have hf2143_m : Measurable f2143 := measurable_const.indicator measurableSet_pattern2143
  have hf3412_m : Measurable f3412 := measurable_const.indicator measurableSet_pattern3412
  have hfFence_m : Measurable fFence := measurable_const.indicator measurableSet_patternFence4
  have hfMatch_m : Measurable fMatch := by
    have hpi : ∀ i : Fin 4, Measurable (fun v : Fin 4 → α × α => v i) := fun i =>
      measurable_pi_apply i
    exact (measurable_compSign_comp (hpi 0) (hpi 1)).mul
      (measurable_compSign_comp (hpi 2) (hpi 3))
  have hIC3 : P3.real patternChain3 = ∫ v, fC3 v ∂P4 := by
    have h := integral_map (μ := P4) (φ := proj3) hproj3_mp.measurable.aemeasurable
      ((measurable_const (a := (1 : ℝ))).indicator
        measurableSet_patternChain3).aestronglyMeasurable
    rw [hproj3_mp.map_eq, integral_indicator_const (1 : ℝ) measurableSet_patternChain3,
      smul_eq_mul, mul_one] at h
    exact h
  have hIA3 : P3.real patternAntichain3 = ∫ v, fA3 v ∂P4 := by
    have h := integral_map (μ := P4) (φ := proj3) hproj3_mp.measurable.aemeasurable
      ((measurable_const (a := (1 : ℝ))).indicator
        measurableSet_patternAntichain3).aestronglyMeasurable
    rw [hproj3_mp.map_eq, integral_indicator_const (1 : ℝ) measurableSet_patternAntichain3,
      smul_eq_mul, mul_one] at h
    exact h
  have hI2143 : P4.real pattern2143 = ∫ v, f2143 v ∂P4 := by
    dsimp only [f2143]
    rw [integral_indicator_const (1 : ℝ) measurableSet_pattern2143, smul_eq_mul, mul_one]
  have hI3412 : P4.real pattern3412 = ∫ v, f3412 v ∂P4 := by
    dsimp only [f3412]
    rw [integral_indicator_const (1 : ℝ) measurableSet_pattern3412, smul_eq_mul, mul_one]
  have hIFence : P4.real patternFence4 = ∫ v, fFence v ∂P4 := by
    dsimp only [fFence]
    rw [integral_indicator_const (1 : ℝ) measurableSet_patternFence4, smul_eq_mul, mul_one]
  have hIKen : kendallTau μ ^ 2 = ∫ v, fMatch v ∂P4 := by
    have hcs_m : Measurable (fun p : (α × α) × (α × α) => compSign p.1 p.2) :=
      measurable_compSign_comp measurable_fst measurable_snd
    have hmap := integral_map (μ := P4)
      (φ := fun v : Fin 4 → α × α => ((v 0, v 1), (v 2, v 3)))
      hpair4_mp.measurable.aemeasurable
      ((hcs_m.comp measurable_fst).mul (hcs_m.comp measurable_snd)).aestronglyMeasurable
    dsimp only [Pi.mul_apply, Function.comp_apply] at hmap
    rw [hpair4_mp.map_eq, integral_prod_mul
      (f := fun p : (α × α) × (α × α) => compSign p.1 p.2)
      (g := fun q : (α × α) × (α × α) => compSign q.1 q.2), ← sq] at hmap
    exact hmap
  have avg_perm : ∀ {f : (Fin 4 → α × α) → ℝ}, Measurable f → (∀ v, |f v| ≤ 1) →
      (∫ v, (∑ e : Equiv.Perm (Fin 4), f (v ∘ e)) ∂P4) = 24 * ∫ v, f v ∂P4 := by
    intro f hf hfb
    have hint : ∀ e : Equiv.Perm (Fin 4), Integrable (fun v => f (v ∘ e)) P4 := fun e =>
      Integrable.of_bound
        (hf.comp (measurePreserving_perm_pi μ e).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hfb (v ∘ e))
    have heq : ∀ e : Equiv.Perm (Fin 4), (∫ v, f (v ∘ e) ∂P4) = ∫ v, f v ∂P4 := by
      intro e
      have hmp := measurePreserving_perm_pi μ e
      have h := integral_map (μ := P4) (φ := fun v => v ∘ e) hmp.measurable.aemeasurable
        hf.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    rw [integral_finsetSum _ fun e _ => hint e]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial, nsmul_eq_mul]
    norm_num
  have hpt : ∀ v : Fin 4 → α × α,
      8 * (∑ e : Equiv.Perm (Fin 4), fC3 (v ∘ e)) +
        8 * (∑ e : Equiv.Perm (Fin 4), fA3 (v ∘ e)) +
        192 * f2143 v + 192 * f3412 v + 96 * fFence v - 88 =
      576 * orderOnlyTwoValuedScore v +
        3 * (∑ e : Equiv.Perm (Fin 4), fMatch (v ∘ e)) := by
    intro v
    let b01 := decide (causalComparable (v 0) (v 1))
    let b02 := decide (causalComparable (v 0) (v 2))
    let b03 := decide (causalComparable (v 0) (v 3))
    let b12 := decide (causalComparable (v 1) (v 2))
    let b13 := decide (causalComparable (v 1) (v 3))
    let b23 := decide (causalComparable (v 2) (v 3))
    let g := graphAdj b01 b02 b03 b12 b13 b23
    have hgad : ∀ i j : Fin 4, i ≠ j → g i j = decide (causalComparable (v i) (v j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | rfl | exact decide_eq_decide.2 (causalComparable_symm _ _)
    have hsign : ∀ i j : Fin 4, i ≠ j → compSign (v i) (v j) = (graphSignInt g i j : ℝ) := by
      intro i j hij
      unfold compSign graphSignInt
      rw [hgad i j hij]
      by_cases h : causalComparable (v i) (v j) <;> simp [h]
    have hdeg : ∀ i : Fin 4, compDegree v i = graphDegNat g i := by
      intro i
      unfold compDegree graphDegNat
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hji, hc⟩; exact ⟨hji, by rw [hgad i j hji.symm]; exact decide_eq_true hc⟩
      · rintro ⟨hji, hg⟩; rw [hgad i j hji.symm, decide_eq_true_iff] at hg; exact ⟨hji, hg⟩
    have hpar : uniformCompDegreeParity v ↔ graphParityBool g = true := by
      simp only [uniformCompDegreeParity, graphParityBool, decide_eq_true_eq, hdeg]
    have h2143_eq : f2143 v = (graph2143Int g : ℝ) := by
      dsimp only [f2143, graph2143Int]
      simp only [Set.indicator_apply, pattern2143, Set.mem_ofPred_eq, hdeg]
      by_cases h : ∀ i : Fin 4, graphDegNat g i = 2 <;> simp [h]
    have h3412_eq : f3412 v = (graph3412Int g : ℝ) := by
      dsimp only [f3412, graph3412Int]
      simp only [Set.indicator_apply, pattern3412, Set.mem_ofPred_eq, hdeg]
      by_cases h : ∀ i : Fin 4, graphDegNat g i = 1 <;> simp [h]
    have hFence_eq : fFence v = (graphFence4Int g : ℝ) := by
      dsimp only [fFence, graphFence4Int]
      simp only [Set.indicator_apply, patternFence4, Set.mem_ofPred_eq, hdeg]
      by_cases h : (Finset.univ.filter fun i : Fin 4 => graphDegNat g i = 1).card = 2 ∧
          (Finset.univ.filter fun i : Fin 4 => graphDegNat g i = 2).card = 2 <;> simp [h]
    have hC3_sum : (∑ e : Equiv.Perm (Fin 4), fC3 (v ∘ e)) =
        (((perm4Tuples.map fun t => graphChain3Int g t.1 t.2.1 t.2.2.1).sum : ℤ) : ℝ) := by
      have heq_f : (∑ e : Equiv.Perm (Fin 4), fC3 (v ∘ e)) =
          ∑ e : Equiv.Perm (Fin 4),
            (patternChain3 (α := α)).indicator (fun _ => (1 : ℝ))
              ![v (e 0), v (e 1), v (e 2)] := by
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [fC3, proj3, Function.comp_apply]
        congr 1; funext i; fin_cases i <;> rfl
      rw [heq_f, sum_perm4_eq (F := fun a b c _ =>
        (patternChain3 (α := α)).indicator (fun _ => (1 : ℝ)) ![v a, v b, v c]),
        Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have hmem := (mem_distinct4Set_iff t).1 (List.mem_toFinset.2 ht)
      dsimp only [Function.comp_apply, graphChain3Int]
      simp only [Set.indicator_apply, patternChain3, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [hgad t.1 t.2.1 hmem.1, hgad t.2.1 t.2.2.1 hmem.2.2.2.1, hgad t.1 t.2.2.1 hmem.2.1]
      by_cases h1 : causalComparable (v t.1) (v t.2.1) <;>
        by_cases h2 : causalComparable (v t.2.1) (v t.2.2.1) <;>
        by_cases h3 : causalComparable (v t.1) (v t.2.2.1) <;>
        simp [h1, h2, h3]
    have hA3_sum : (∑ e : Equiv.Perm (Fin 4), fA3 (v ∘ e)) =
        (((perm4Tuples.map fun t => graphAnti3Int g t.1 t.2.1 t.2.2.1).sum : ℤ) : ℝ) := by
      have heq_f : (∑ e : Equiv.Perm (Fin 4), fA3 (v ∘ e)) =
          ∑ e : Equiv.Perm (Fin 4),
            (patternAntichain3 (α := α)).indicator (fun _ => (1 : ℝ))
              ![v (e 0), v (e 1), v (e 2)] := by
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [fA3, proj3, Function.comp_apply]
        congr 1; funext i; fin_cases i <;> rfl
      rw [heq_f, sum_perm4_eq (F := fun a b c _ =>
        (patternAntichain3 (α := α)).indicator (fun _ => (1 : ℝ)) ![v a, v b, v c]),
        Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have hmem := (mem_distinct4Set_iff t).1 (List.mem_toFinset.2 ht)
      dsimp only [Function.comp_apply, graphAnti3Int]
      simp only [Set.indicator_apply, patternAntichain3, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [hgad t.1 t.2.1 hmem.1, hgad t.2.1 t.2.2.1 hmem.2.2.2.1, hgad t.1 t.2.2.1 hmem.2.1]
      by_cases h1 : causalComparable (v t.1) (v t.2.1) <;>
        by_cases h2 : causalComparable (v t.2.1) (v t.2.2.1) <;>
        by_cases h3 : causalComparable (v t.1) (v t.2.2.1) <;>
        simp [h1, h2, h3]
    have hM_sum : (∑ e : Equiv.Perm (Fin 4), fMatch (v ∘ e)) =
        (((perm4Tuples.map fun t =>
          graphSignInt g t.1 t.2.1 * graphSignInt g t.2.2.1 t.2.2.2).sum : ℤ) : ℝ) := by
      dsimp only [fMatch, Function.comp_apply]
      rw [sum_perm4_eq (F := fun a b c d => compSign (v a) (v b) * compSign (v c) (v d)),
        Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have hmem := (mem_distinct4Set_iff t).1 (List.mem_toFinset.2 ht)
      dsimp only [Function.comp_apply]
      rw [hsign t.1 t.2.1 hmem.1, hsign t.2.2.1 t.2.2.2 hmem.2.2.2.2.2]
      push_cast
      rfl
    have hscore_eq : 576 * orderOnlyTwoValuedScore v =
        (((if graphParityBool g then (32 : ℤ) else -16) : ℤ) : ℝ) := by
      unfold orderOnlyTwoValuedScore
      by_cases hp : graphParityBool g = true
      · have hup : uniformCompDegreeParity v := hpar.2 hp
        simp only [hp, ↓reduceIte, hup]
        norm_num
      · have hup : ¬ uniformCompDegreeParity v := fun h => hp (hpar.1 h)
        have hpf : graphParityBool g = false := Bool.eq_false_iff.2 hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, hup]
        norm_num
    rw [hC3_sum, hA3_sum, h2143_eq, h3412_eq, hFence_eq, hscore_eq, hM_sum]
    have hint_id := congrArg (Int.cast (R := ℝ)) (graph_sixPattern_int b01 b02 b03 b12 b13 b23)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hint_id
    exact hint_id
  have h192_lhs : (∫ v, (8 * (∑ e : Equiv.Perm (Fin 4), fC3 (v ∘ e)) +
        8 * (∑ e : Equiv.Perm (Fin 4), fA3 (v ∘ e)) +
        192 * f2143 v + 192 * f3412 v + 96 * fFence v - 88) ∂P4) =
      192 * (sixPatternStat μ - 11 / 24) := by
    have hC3_int : Integrable (fun v => 8 * ∑ e : Equiv.Perm (Fin 4), fC3 (v ∘ e)) P4 :=
      (integrable_finsetSum _ fun e _ => Integrable.of_bound
        (hfC3_m.comp (measurePreserving_perm_pi μ e).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          dsimp only [fC3, Function.comp_apply]
          rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)).const_mul 8
    have hA3_int : Integrable (fun v => 8 * ∑ e : Equiv.Perm (Fin 4), fA3 (v ∘ e)) P4 :=
      (integrable_finsetSum _ fun e _ => Integrable.of_bound
        (hfA3_m.comp (measurePreserving_perm_pi μ e).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          dsimp only [fA3, Function.comp_apply]
          rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)).const_mul 8
    have h2143_int : Integrable (fun v => 192 * f2143 v) P4 :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_pattern2143).const_mul 192
    have h3412_int : Integrable (fun v => 192 * f3412 v) P4 :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_pattern3412).const_mul 192
    have hFence_int : Integrable (fun v => 96 * fFence v) P4 :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_patternFence4).const_mul 96
    have hc_int : Integrable (fun _ : Fin 4 → α × α => (88 : ℝ)) P4 := integrable_const 88
    rw [integral_sub
        (int_add' (int_add' (int_add' (int_add' hC3_int hA3_int) h2143_int) h3412_int) hFence_int)
        hc_int,
      integral_add (int_add' (int_add' (int_add' hC3_int hA3_int) h2143_int) h3412_int) hFence_int,
      integral_add (int_add' (int_add' hC3_int hA3_int) h2143_int) h3412_int,
      integral_add (int_add' hC3_int hA3_int) h2143_int,
      integral_add hC3_int hA3_int,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      avg_perm hfC3_m (fun v => by
        dsimp only [fC3]; simp [Set.indicator_apply]; split_ifs <;> norm_num),
      avg_perm hfA3_m (fun v => by
        dsimp only [fA3]; simp [Set.indicator_apply]; split_ifs <;> norm_num),
      ← hIC3, ← hIA3, ← hI2143, ← hI3412, ← hIFence]
    unfold sixPatternStat
    ring
  have h192_rhs : (∫ v, (576 * orderOnlyTwoValuedScore v +
        3 * (∑ e : Equiv.Perm (Fin 4), fMatch (v ∘ e))) ∂P4) =
      192 * ((3 / 16 : ℝ) * orderOnlyFourEventStat μ + (3 / 8 : ℝ) * kendallTau μ ^ 2) := by
    have htv_int : Integrable (fun v : Fin 4 → α × α => 576 * orderOnlyTwoValuedScore v) P4 :=
      (Integrable.of_bound measurable_orderOnlyTwoValuedScore.aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs]; unfold orderOnlyTwoValuedScore
          split_ifs <;> norm_num)).const_mul 576
    have hm_int : Integrable (fun v => 3 * ∑ e : Equiv.Perm (Fin 4), fMatch (v ∘ e)) P4 :=
      (integrable_finsetSum _ fun e _ => Integrable.of_bound
        (hfMatch_m.comp (measurePreserving_perm_pi μ e).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun v => by
          dsimp only [fMatch, Function.comp_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_compSign, abs_compSign]; norm_num)).const_mul 3
    rw [integral_add htv_int hm_int, integral_const_mul, integral_const_mul,
      avg_perm hfMatch_m (fun v => by
        dsimp only [fMatch]; rw [abs_mul, abs_compSign, abs_compSign]; norm_num),
      ← hIKen, orderOnlyFourEventStat_eq_sixteen_mul_twoValued μ]
    unfold orderOnlyTwoValuedStat
    ring
  have h192 : 192 * (sixPatternStat μ - 11 / 24) =
      192 * ((3 / 16 : ℝ) * orderOnlyFourEventStat μ + (3 / 8 : ℝ) * kendallTau μ ^ 2) := by
    rw [← h192_lhs, ← h192_rhs]
    exact integral_congr_ae (ae_of_all _ hpt)
  linarith

private theorem kendallTau_unitSquareUniform : kendallTau unitSquareUniform = 0 := by
  unfold kendallTau unitSquareUniform
  have heq : (fun p : (I × I) × (I × I) => compSign p.1 p.2) =
      fun p => 2 * MyrheimMeyerTwoDimensional.comparable.indicator (fun _ => (1 : ℝ)) p - 1 := by
    funext p
    unfold compSign causalComparable
    simp only [Set.indicator_apply, MyrheimMeyerTwoDimensional.comparable, Set.mem_ofPred_eq,
      MyrheimMeyerTwoDimensional.event_precedes_iff]
    by_cases h : (p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2) ∨ (p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2)
    · simp only [h, ↓reduceIte]; norm_num
    · simp only [h, ↓reduceIte]; norm_num
  have hcm : MeasurableSet MyrheimMeyerTwoDimensional.comparable := by
    have hset : MyrheimMeyerTwoDimensional.comparable =
        {p : (I × I) × (I × I) | causalComparable p.1 p.2} := by
      ext p
      simp only [MyrheimMeyerTwoDimensional.comparable, Set.mem_ofPred_eq,
        MyrheimMeyerTwoDimensional.event_precedes_iff, causalComparable]
    rw [hset]
    exact measurableSet_causalComparable measurable_fst measurable_snd
  rw [heq, ← Measure.volume_eq_prod]
  have hi : Integrable (fun p : (I × I) × (I × I) =>
      2 * MyrheimMeyerTwoDimensional.comparable.indicator (fun _ => (1 : ℝ)) p) volume :=
    ((integrable_const (1 : ℝ)).indicator hcm).const_mul 2
  rw [integral_sub hi (integrable_const 1), integral_const_mul,
    integral_indicator_const _ hcm, integral_const, probReal_univ, one_smul,
    smul_eq_mul, mul_one, measureReal_def, MyrheimMeyerTwoDimensional.comparable_probability]
  norm_num

theorem crudele_dukes_noel_six_pattern_corollary
    (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    sixPatternStat μ - 11 / 24 =
      (3 / 16 : ℝ) * orderOnlyFourEventStat μ + (3 / 8 : ℝ) * kendallTau μ ^ 2 ∧
    11 / 24 ≤ sixPatternStat μ ∧
    (sixPatternStat μ = 11 / 24 ↔ μ = unitSquareUniform) := by
  have : IsProbabilityMeasure μ := isProb_of_map_fst hX
  have hid := sixPatternStat_identity μ
  have hT1 := orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform μ hX hY
  have hge : 11 / 24 ≤ sixPatternStat μ := by
    have h1 := hT1.2.2.1
    have h2 : 0 ≤ kendallTau μ ^ 2 := sq_nonneg _
    linarith
  refine ⟨hid, hge, ?_⟩
  constructor
  · intro hzero
    have h1 := hT1.2.2.1
    have h2 : 0 ≤ kendallTau μ ^ 2 := sq_nonneg _
    have hord0 : orderOnlyFourEventStat μ = 0 := by linarith
    exact hT1.2.2.2.1 hord0
  · intro hvol
    rw [hvol] at hid
    have hord0 : orderOnlyFourEventStat unitSquareUniform = 0 := by
      have : μ = unitSquareUniform := hvol
      rw [← this]
      exact hT1.2.2.2.2 hvol
    rw [hvol]
    rw [hord0, kendallTau_unitSquareUniform] at hid
    linarith

private theorem noAtoms_of_nullSingleton_real' {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : ∀ x : ℝ, μ {x} = 0) : NoAtoms μ := by
  rw [noAtoms_iff_forall_exists]
  intro s hs hpos
  have hne0 : μ s ≠ 0 := hpos.ne'
  have htop : μ s ≠ ⊤ := measure_ne_top μ s
  let ν : Measure ℝ := (μ s)⁻¹ • μ.restrict s
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hne0 htop]
  have hν0 : ∀ x : ℝ, ν {x} = 0 := by
    intro x
    have hle : μ.restrict s {x} ≤ μ {x} := Measure.restrict_apply_le s {x}
    rw [h0 x, nonpos_iff_eq_zero] at hle
    simp [ν, hle]
  have hcont : Continuous (ProbabilityTheory.cdf ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [(ProbabilityTheory.monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim]
    rw [(ProbabilityTheory.cdf ν).rightLim_eq x]
    have hsing : (ProbabilityTheory.cdf ν).measure {x} = 0 := by
      rw [ProbabilityTheory.measure_cdf]
      exact hν0 x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
    exact le_antisymm ((ProbabilityTheory.monotone_cdf ν).leftLim_le le_rfl) hsing
  have hbot := (ProbabilityTheory.tendsto_cdf_atBot ν).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hbot
  have ha_lt : ProbabilityTheory.cdf ν a < 1 / 2 := ha a le_rfl
  have htop_lim := (ProbabilityTheory.tendsto_cdf_atTop ν).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 htop_lim
  have hb_gt : 1 / 2 < ProbabilityTheory.cdf ν b := hb b le_rfl
  have hab : a ≤ b := by
    by_contra hlt
    linarith [ProbabilityTheory.monotone_cdf ν (le_of_not_ge hlt)]
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha_lt.le, hb_gt.le⟩
  have hmul : μ (s ∩ Set.Iic c) = μ s * ENNReal.ofReal (1 / 2) := by
    have hνc : ν (Set.Iic c) = ENNReal.ofReal (1 / 2) := by
      rw [← ProbabilityTheory.ofReal_cdf ν c, hc]
    have hνc' : ν (Set.Iic c) = (μ s)⁻¹ * μ (s ∩ Set.Iic c) := by
      rw [smul_apply, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, smul_eq_mul]
    calc
      μ (s ∩ Set.Iic c) = μ s * ((μ s)⁻¹ * μ (s ∩ Set.Iic c)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 htop, one_mul]
      _ = μ s * ENNReal.ofReal (1 / 2) := by rw [← hνc', hνc]
  refine ⟨s ∩ Set.Iic c, Set.inter_subset_left, hs.inter measurableSet_Iic, ?_, ?_⟩
  · rw [hmul]
    exact ENNReal.mul_pos hne0 (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · rw [hmul]
    have hfin_prod : μ s * ENNReal.ofReal (1 / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_lt_toReal hfin_prod htop, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    linarith [ENNReal.toReal_pos hne0 htop]

private theorem conformalRectMeasure_noAtoms
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p) :
    let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
    NoAtoms (ν.map Prod.fst) ∧ NoAtoms (ν.map Prod.snd) := by
  dsimp only
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  have hprob : IsProbabilityMeasure ν :=
    (fourEventStat_conformal_rect_zero_iff_product a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos).1
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hX0 : ∀ x : ℝ, (ν.map Prod.fst) {x} = 0 := by
    intro x
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {x} = ({x} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    change ((conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω) _ = 0
    rw [smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (({x} : Set ℝ) ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hac : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω ≪ (volume : Measure (ℝ × ℝ)) :=
      (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
    rw [hac hvol0, mul_zero]
  have hY0 : ∀ y : ℝ, (ν.map Prod.snd) {y} = 0 := by
    intro y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y)]
    have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {y} = (Set.univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    change ((conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω) _ = 0
    rw [smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({y} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hac : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω ≪ (volume : Measure (ℝ × ℝ)) :=
      (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
    rw [hac hvol0, mul_zero]
  exact ⟨noAtoms_of_nullSingleton_real' hX0, noAtoms_of_nullSingleton_real' hY0⟩

theorem orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p)
    (hΩ_smooth : ContDiffOn ℝ 2 Ω (openLightRayRect a₁ b₁ a₂ b₂)) :
    IsProbabilityMeasure (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) ∧
    (orderOnlyFourEventStat (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) = 0 ↔
      ∃ f g : ℝ → ℝ,
        (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
        (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
        ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v) ∧
    (orderOnlyFourEventStat (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) = 0 ↔
      ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
        conformalGaussCurvature Ω (u, v) = 0) := by
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  have hprob : IsProbabilityMeasure ν :=
    (fourEventStat_conformal_rect_zero_iff_product a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos).1
  obtain ⟨hnoX, hnoY⟩ := conformalRectMeasure_noAtoms a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  have hT2 := orderOnly_fourEvent_atomless_marginals_zero_iff_indep ν
  have hD2 := fourEventStat_atomless_zero_iff_indep ν
  have hDf := fourEventStat_conformal_rect_zero_iff_product_and_flat a₁ b₁ a₂ b₂ hab₁ hab₂ Ω
    hΩ_cont hΩ_pos hΩ_smooth
  have hequiv : orderOnlyFourEventStat ν = 0 ↔ fourEventStat (rankLaw ν) = 0 :=
    hT2.2.2.2.trans hD2.2.2.1.symm
  refine ⟨hprob, hequiv.trans hDf.1, (hequiv.trans hDf.2).trans ?_⟩
  constructor
  · intro h u hu v hv
    unfold conformalGaussCurvature
    rw [h u hu v hv, mul_zero]
  · intro h u hu v hv
    have hK := h u hu v hv
    unfold conformalGaussCurvature at hK
    have hpos : 0 < Ω (u, v) :=
      hΩ_pos (u, v) ⟨Set.Ioo_subset_Icc_self hu, Set.Ioo_subset_Icc_self hv⟩
    have hne : -(2 / Ω (u, v)) ≠ 0 := by
      have : 0 < 2 / Ω (u, v) := div_pos (by norm_num) hpos
      linarith
    exact (mul_eq_zero.1 hK).resolve_left hne

private theorem measurePreserving_block' {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving
      (fun (s : Fin (4 * m) → β) (k : Fin m) (j : Fin 4) => s ⟨4 * k.val + j.val, by omega⟩)
      (Measure.pi fun _ : Fin (4 * m) => μ)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin 4 => μ) := by
  let e : (Fin (4 * m) → β) ≃ᵐ (Fin m → Fin 4 → β) :=
    { toFun := fun s k j => s ⟨4 * k.val + j.val, by omega⟩
      invFun := fun g i => g ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
      left_inv := fun s => by
        funext i; dsimp only; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun g => by
        funext k j
        have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
        simp only [hk', hj']
      measurable_toFun :=
        Measurable.of_eval fun k => Measurable.of_eval fun j => measurable_pi_apply _
      measurable_invFun :=
        Measurable.of_eval fun i =>
          (measurable_pi_apply (⟨i.val % 4, by omega⟩ : Fin 4)).comp
            (measurable_pi_apply (⟨i.val / 4, by omega⟩ : Fin m)) }
  let idx : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun kj => ⟨4 * kj.1.val + kj.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
      left_inv := fun ⟨k, j⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun i => by apply Fin.ext; dsimp; omega }
  have hsymm : MeasurePreserving e.symm
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin 4 => μ)
      (Measure.pi fun _ : Fin (4 * m) => μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [e.symm.map_apply]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun k : Fin m => Set.univ.pi fun j : Fin 4 =>
          s ⟨4 * k.val + j.val, by omega⟩ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h k j
        have hkj := h (idx (k, j))
        have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
        change g ⟨(4 * k.val + j.val) / 4, _⟩ ⟨(4 * k.val + j.val) % 4, _⟩ ∈
          s ⟨4 * k.val + j.val, _⟩ at hkj
        simpa only [hk', hj'] using hkj
      · intro h i
        have hi := h ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
        have heq : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * m)) = i := by
          apply Fin.ext; dsimp; omega
        change g ⟨i.val / 4, _⟩ ⟨i.val % 4, _⟩ ∈ s i
        simpa only [heq] using hi
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv idx (fun kj => μ (s (idx kj))) (fun i => μ (s i)) fun _ => rfl
  exact hsymm.symm e.symm

private theorem exp_hoeffding_le_delta {c m ε δ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (2 / δ) / (c * ε ^ 2) ≤ m) :
    2 * Real.exp (-c * m * ε ^ 2) ≤ δ := by
  have hce : 0 < c * ε ^ 2 := mul_pos hc (sq_pos_of_pos hε)
  have hlog : Real.log (2 / δ) ≤ c * m * ε ^ 2 := by
    have h1 := (div_le_iff₀ hce).1 hm
    linarith
  have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by
    rw [Real.log_div hδ.ne' (by norm_num), Real.log_div (by norm_num) hδ.ne']
    ring
  have hneg : -c * m * ε ^ 2 ≤ Real.log (δ / 2) := by linarith
  have hexp : Real.exp (-c * m * ε ^ 2) ≤ δ / 2 :=
    (Real.exp_le_exp.2 hneg).trans_eq (Real.exp_log (by positivity))
  linarith

private theorem twoValued_generic_hoeffding
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (f : (Fin 4 → ℝ × ℝ) → ℝ) (hf_m : Measurable f)
    (hf_b : ∀ v, |f v| ≤ 3)
    (hf_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν), f v ∈ Set.Icc (-1 / 36 : ℝ) (1 / 18))
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    let stat : ℝ := ∫ v, f v ∂(Measure.pi fun _ : Fin 4 => ν)
    let emp : (Fin (4 * m) → ℝ × ℝ) → ℝ := fun s => (∑ k : Fin m, f (groupSlice k s)) / (m : ℝ)
    (∫ s, emp s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) = stat ∧
    (Measure.pi fun _ : Fin (4 * m) => ν).real {s | ε ≤ |emp s - stat|} ≤
      2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) := by
  dsimp only
  let P4 : Measure (Fin 4 → ℝ × ℝ) := Measure.pi fun _ : Fin 4 => ν
  let Pm : Measure (Fin m → Fin 4 → ℝ × ℝ) := Measure.pi fun _ : Fin m => P4
  let P4m : Measure (Fin (4 * m) → ℝ × ℝ) := Measure.pi fun _ : Fin (4 * m) => ν
  let stat : ℝ := ∫ v, f v ∂P4
  let block : (Fin (4 * m) → ℝ × ℝ) → (Fin m → Fin 4 → ℝ × ℝ) := fun s k => groupSlice k s
  have hmp : MeasurePreserving block P4m Pm := measurePreserving_block' ν m
  let empB : (Fin m → Fin 4 → ℝ × ℝ) → ℝ := fun g => (∑ k : Fin m, f (g k)) / (m : ℝ)
  have hempB_m : Measurable empB :=
    (Finset.measurable_fun_sum Finset.univ fun k _ => hf_m.comp (measurable_pi_apply k)).div_const _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hint_k : ∀ k : Fin m, Integrable (fun g : Fin m → Fin 4 → ℝ × ℝ => f (g k)) Pm := fun k =>
    Integrable.of_bound (hf_m.comp (measurable_pi_apply k)).aestronglyMeasurable 3
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hf_b (g k))
  have hexp_k : ∀ k : Fin m, (∫ g, f (g k) ∂Pm) = stat := by
    intro k
    have heval := measurePreserving_eval (fun _ : Fin m => P4) k
    have hmap := integral_map (μ := Pm) (φ := Function.eval k)
      heval.measurable.aemeasurable hf_m.aestronglyMeasurable
    rw [heval.map_eq] at hmap
    exact hmap.symm
  have hexp : (∫ s, (∑ k : Fin m, f (groupSlice k s)) / (m : ℝ) ∂P4m) = stat := by
    have hmap := integral_map (μ := P4m) (φ := block)
      hmp.measurable.aemeasurable hempB_m.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    change (∫ s, empB (block s) ∂P4m) = stat
    rw [← hmap]
    simp only [empB, integral_div, integral_finsetSum _ fun k _ => hint_k k,
      hexp_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  refine ⟨hexp, ?_⟩
  have hmeas_ev : MeasurableSet {g : Fin m → Fin 4 → ℝ × ℝ | ε ≤ |empB g - stat|} := by
    refine measurableSet_le measurable_const ?_
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hempB_m.sub measurable_const).norm
  have htail_eq : P4m.real {s | ε ≤ |(∑ k : Fin m, f (groupSlice k s)) / (m : ℝ) - stat|} =
      Pm.real {g | ε ≤ |empB g - stat|} := by
    have hpre : {s | ε ≤ |(∑ k : Fin m, f (groupSlice k s)) / (m : ℝ) - stat|} =
        block ⁻¹' {g | ε ≤ |empB g - stat|} := rfl
    rw [hpre, measureReal_def, hmp.measure_preimage hmeas_ev.nullMeasurableSet, ← measureReal_def]
  rw [htail_eq]
  let X : Fin m → (Fin m → Fin 4 → ℝ × ℝ) → ℝ := fun k g => f (g k) - stat
  have hX_indep : iIndepFun X Pm :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => P4)
      (X := fun _ v => f v - stat)
      fun _ => (hf_m.sub measurable_const).aemeasurable
  have hnegX_indep : iIndepFun (fun k => -X k) Pm :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => P4)
      (X := fun _ v => -(f v - stat))
      fun _ => (hf_m.sub measurable_const).neg.aemeasurable
  let c : NNReal := (1 : NNReal) / 576
  have hc_eq : ((‖(1 / 18 : ℝ) - (-1 / 36)‖₊ / 2) ^ 2 : NNReal) = c := by
    ext
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs]
    norm_num
  have hX_subG : ∀ k : Fin m, HasSubgaussianMGF (X k) c Pm := by
    intro k
    have heval := measurePreserving_eval (fun _ : Fin m => P4) k
    have hae_k : ∀ᵐ g ∂Pm, f (g k) ∈ Set.Icc (-1 / 36 : ℝ) (1 / 18) :=
      heval.quasiMeasurePreserving.ae hf_ae
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (μ := Pm) (X := fun g : Fin m → Fin 4 → ℝ × ℝ => f (g k))
      (a := (-1 / 36 : ℝ)) (b := (1 / 18 : ℝ))
      (hf_m.comp (measurable_pi_apply k)).aemeasurable hae_k
    rw [hexp_k k, hc_eq] at hsub
    exact hsub
  have hnegX_subG : ∀ k : Fin m, HasSubgaussianMGF (-X k) c Pm := fun k => (hX_subG k).neg
  have hsum_c : (2 * ((∑ _k : Fin m, c : NNReal) : ℝ)) = (m : ℝ) / 288 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hupper : Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ≤
      Real.exp (-288 * (m : ℝ) * ε ^ 2) := by
    have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hX_indep (s := Finset.univ) (c := fun _ => c) (fun k _ => hX_subG k)
      (mul_nonneg hm_pos.le hε)
    refine h1.trans_eq ?_
    congr 1; rw [hsum_c]; field_simp [hm_ne]
  have hlower : Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} ≤
      Real.exp (-288 * (m : ℝ) * ε ^ 2) := by
    have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hnegX_indep (s := Finset.univ) (c := fun _ => c) (fun k _ => hnegX_subG k)
      (mul_nonneg hm_pos.le hε)
    refine h1.trans_eq ?_
    congr 1; rw [hsum_c]; field_simp [hm_ne]
  have hsub_union : {g | ε ≤ |empB g - stat|} ⊆
      {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ∪ {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} := by
    intro g hg
    have hsum_eq : (∑ k : Fin m, X k g) = (m : ℝ) * (empB g - stat) := by
      simp only [X, empB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hneg_sum : (∑ k : Fin m, (-X k) g) = -(∑ k : Fin m, X k g) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    have habs : (m : ℝ) * ε ≤ |∑ k : Fin m, X k g| := by
      rw [hsum_eq, abs_mul, abs_of_pos hm_pos]
      exact mul_le_mul_of_nonneg_left hg hm_pos.le
    rcases le_abs.1 habs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (show (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g by rw [hneg_sum]; exact hneg)
  calc
    Pm.real {g | ε ≤ |empB g - stat|}
        ≤ Pm.real ({g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ∪
            {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g}) := measureReal_mono hsub_union
    _ ≤ Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} +
          Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} := measureReal_union_le _ _
    _ ≤ Real.exp (-288 * (m : ℝ) * ε ^ 2) + Real.exp (-288 * (m : ℝ) * ε ^ 2) :=
          add_le_add hupper hlower
    _ = 2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) := by ring

private def permFourScoreInt (y : Fin 4 → Fin 4) (a b c d : Fin 4) : ℤ :=
  (if b ≤ a ∧ y b ≤ y a ∧ c ≤ a ∧ y c ≤ y a then 1 else 0) +
  2 * (if c ≤ a ∧ y c ≤ y b ∧ d ≤ a ∧ y d ≤ y b then 1 else 0) -
  2 * (if b ≤ a ∧ y b ≤ y a ∧ c ≤ a ∧ y d ≤ y a then 1 else 0)

private def eval4 (y0 y1 y2 y3 : Fin 4) : Fin 4 → Fin 4
  | 0 => y0
  | 1 => y1
  | 2 => y2
  | 3 => y3

private theorem permFourScore_sum_twoValued :
    ∀ p ∈ perm4Tuples,
      let y : Fin 4 → Fin 4 := eval4 p.1 p.2.1 p.2.2.1 p.2.2.2
      let S : ℤ := (perm4Tuples.map fun t => permFourScoreInt y t.1 t.2.1 t.2.2.1 t.2.2.2).sum
      S = 4 ∨ S = 2 := by
  intro p hp
  simp only [perm4Tuples, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fin4_rank_equiv (f : Fin 4 → ℝ) (hinj : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i j : Fin 4, f i ≤ f j ↔ p i ≤ p j := by
  let rk : Fin 4 → Fin 4 := fun i =>
    ⟨(Finset.univ.filter fun j : Fin 4 => f j < f i).card, by
      have hss : (Finset.univ.filter fun j : Fin 4 => f j < f i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hi : i ∈ Finset.univ.filter fun j : Fin 4 => f j < f i := by
          rw [h]; exact Finset.mem_univ i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hi
      exact (Finset.card_lt_card hss).trans_eq (Fintype.card_fin 4)⟩
  have hlt : ∀ i j : Fin 4, f i < f j → rk i < rk j := by
    intro i j hij
    change (Finset.univ.filter fun k : Fin 4 => f k < f i).card <
      (Finset.univ.filter fun k : Fin 4 => f k < f j).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij
    · have hi : i ∈ Finset.univ.filter fun k : Fin 4 => f k < f j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hij
      rw [← heq] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hi
  have hiff : ∀ i j : Fin 4, f i ≤ f j ↔ rk i ≤ rk j := by
    intro i j
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact ⟨fun _ => (hlt i j h).le, fun _ => h.le⟩
    · have hij : i = j := hinj h
      subst hij; simp
    · have hgt : rk j < rk i := hlt j i h
      exact ⟨fun hle => (not_lt.2 hle h).elim, fun hle => (not_lt.2 hle hgt).elim⟩
  have hrkinj : Function.Injective rk := by
    intro i j h
    have h1 : f i ≤ f j := (hiff i j).2 h.le
    have h2 : f j ≤ f i := (hiff j i).2 h.symm.le
    exact hinj (le_antisymm h1 h2)
  exact ⟨Equiv.ofBijective rk (Finite.injective_iff_bijective.1 hrkinj), hiff⟩

private theorem fourEventSymmScore_twoValued_of_tieFree (v : Fin 4 → ℝ × ℝ)
    (htf : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2) :
    fourEventSymmScore v = 1 / 18 ∨ fourEventSymmScore v = -1 / 36 := by
  have hinjX : Function.Injective (fun i : Fin 4 => (v i).1) := fun i j h => by
    by_contra hij; exact (htf i j hij).1 h
  have hinjY : Function.Injective (fun i : Fin 4 => (v i).2) := fun i j h => by
    by_contra hij; exact (htf i j hij).2 h
  obtain ⟨σx, hσx⟩ := fin4_rank_equiv (fun i => (v i).1) hinjX
  obtain ⟨σy, hσy⟩ := fin4_rank_equiv (fun i => (v i).2) hinjY
  let π : Equiv.Perm (Fin 4) := σx.symm.trans σy
  let y : Fin 4 → Fin 4 := eval4 (π 0) (π 1) (π 2) (π 3)
  have hy_eq : ∀ a : Fin 4, y a = π a := fun a => by fin_cases a <;> rfl
  have hscore_e : ∀ e : Equiv.Perm (Fin 4),
      fourEventScore (v ∘ ⇑(σx.symm * e)) =
        (permFourScoreInt y (e 0) (e 1) (e 2) (e 3) : ℝ) - 1 / 9 := by
    intro e
    have hxle : ∀ i j : Fin 4, (v (σx.symm (e i))).1 ≤ (v (σx.symm (e j))).1 ↔ e i ≤ e j := by
      intro i j
      rw [hσx, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hyle : ∀ i j : Fin 4,
        (v (σx.symm (e i))).2 ≤ (v (σx.symm (e j))).2 ↔ y (e i) ≤ y (e j) := by
      intro i j
      rw [hσy, hy_eq, hy_eq]
      rfl
    have hI1 : (v ∘ ⇑(σx.symm * e) ∈ patternI1) ↔
        (e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 0)) := by
      simp only [patternI1, Set.mem_ofPred_eq, Function.comp_apply, Equiv.Perm.mul_apply,
        hxle, hyle]
    have hI2 : (v ∘ ⇑(σx.symm * e) ∈ patternI2) ↔
        (e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 3) ≤ y (e 0)) := by
      simp only [patternI2, Set.mem_ofPred_eq, Function.comp_apply, Equiv.Perm.mul_apply,
        hxle, hyle]
    have hI3 : (v ∘ ⇑(σx.symm * e) ∈ patternI3) ↔
        (e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 1) ∧ e 3 ≤ e 0 ∧ y (e 3) ≤ y (e 1)) := by
      simp only [patternI3, Set.mem_ofPred_eq, Function.comp_apply, Equiv.Perm.mul_apply,
        hxle, hyle]
    have hv1 : patternI1.indicator (fun _ => (1 : ℝ)) (v ∘ ⇑(σx.symm * e)) =
        (((if e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 0)
            then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      by_cases h : e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 0)
      · rw [Set.indicator_of_mem (hI1.2 h)]
        simp only [h, and_self, ↓reduceIte, Int.cast_one]
      · rw [Set.indicator_of_notMem (fun hm => h (hI1.1 hm))]
        simp only [h, ↓reduceIte, Int.cast_zero]
    have hv2 : patternI2.indicator (fun _ => (1 : ℝ)) (v ∘ ⇑(σx.symm * e)) =
        (((if e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 3) ≤ y (e 0)
            then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      by_cases h : e 1 ≤ e 0 ∧ y (e 1) ≤ y (e 0) ∧ e 2 ≤ e 0 ∧ y (e 3) ≤ y (e 0)
      · rw [Set.indicator_of_mem (hI2.2 h)]
        simp only [h, and_self, ↓reduceIte, Int.cast_one]
      · rw [Set.indicator_of_notMem (fun hm => h (hI2.1 hm))]
        simp only [h, ↓reduceIte, Int.cast_zero]
    have hv3 : patternI3.indicator (fun _ => (1 : ℝ)) (v ∘ ⇑(σx.symm * e)) =
        (((if e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 1) ∧ e 3 ≤ e 0 ∧ y (e 3) ≤ y (e 1)
            then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      by_cases h : e 2 ≤ e 0 ∧ y (e 2) ≤ y (e 1) ∧ e 3 ≤ e 0 ∧ y (e 3) ≤ y (e 1)
      · rw [Set.indicator_of_mem (hI3.2 h)]
        simp only [h, and_self, ↓reduceIte, Int.cast_one]
      · rw [Set.indicator_of_notMem (fun hm => h (hI3.1 hm))]
        simp only [h, ↓reduceIte, Int.cast_zero]
    unfold fourEventScore permFourScoreInt
    rw [hv1, hv2, hv3]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have hsum_eq : (∑ e : Equiv.Perm (Fin 4), fourEventScore (v ∘ e)) =
      ∑ e : Equiv.Perm (Fin 4), fourEventScore (v ∘ ⇑(σx.symm * e)) :=
    (Fintype.sum_equiv (Equiv.mulLeft σx.symm)
      (fun e => fourEventScore (v ∘ ⇑(σx.symm * e)))
      (fun e => fourEventScore (v ∘ e)) fun _ => rfl).symm
  unfold fourEventSymmScore
  rw [hsum_eq]
  simp_rw [hscore_e]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial, nsmul_eq_mul,
    sum_perm4_eq (F := fun a b c d => (permFourScoreInt y a b c d : ℝ))]
  have hcast : (perm4Tuples.map fun t => (permFourScoreInt y t.1 t.2.1 t.2.2.1 t.2.2.2 : ℝ)).sum =
      (((perm4Tuples.map fun t => permFourScoreInt y t.1 t.2.1 t.2.2.1 t.2.2.2).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hcast]
  have hp_mem : (π 0, π 1, π 2, π 3) ∈ perm4Tuples := by
    rw [← List.mem_toFinset]
    change (π 0, π 1, π 2, π 3) ∈ distinct4Set
    rw [mem_distinct4Set_iff]
    exact ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
      π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩
  rcases permFourScore_sum_twoValued (π 0, π 1, π 2, π 3) hp_mem with h4 | h2
  · left
    change ((perm4Tuples.map fun t => permFourScoreInt y t.1 t.2.1 t.2.2.1 t.2.2.2).sum : ℤ) = 4
      at h4
    rw [h4]
    norm_num
  · right
    change ((perm4Tuples.map fun t => permFourScoreInt y t.1 t.2.1 t.2.2.1 t.2.2.2).sum : ℤ) = 2
      at h2
    rw [h2]
    norm_num

private theorem measurable_fourEventScore' {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    Measurable (fourEventScore (α := α)) := by
  have hpi : ∀ i : Fin 4, Measurable (fun v : Fin 4 → α × α => v i) :=
    fun i => measurable_pi_apply i
  have hI1 : MeasurableSet (patternI1 (α := α)) :=
    (measurableSet_le_fun' (measurable_fst.comp (hpi 1)) (measurable_fst.comp (hpi 0))).inter
      ((measurableSet_le_fun' (measurable_snd.comp (hpi 1)) (measurable_snd.comp (hpi 0))).inter
        ((measurableSet_le_fun' (measurable_fst.comp (hpi 2)) (measurable_fst.comp (hpi 0))).inter
          (measurableSet_le_fun' (measurable_snd.comp (hpi 2)) (measurable_snd.comp (hpi 0)))))
  have hI2 : MeasurableSet (patternI2 (α := α)) :=
    (measurableSet_le_fun' (measurable_fst.comp (hpi 1)) (measurable_fst.comp (hpi 0))).inter
      ((measurableSet_le_fun' (measurable_snd.comp (hpi 1)) (measurable_snd.comp (hpi 0))).inter
        ((measurableSet_le_fun' (measurable_fst.comp (hpi 2)) (measurable_fst.comp (hpi 0))).inter
          (measurableSet_le_fun' (measurable_snd.comp (hpi 3)) (measurable_snd.comp (hpi 0)))))
  have hI3 : MeasurableSet (patternI3 (α := α)) :=
    (measurableSet_le_fun' (measurable_fst.comp (hpi 2)) (measurable_fst.comp (hpi 0))).inter
      ((measurableSet_le_fun' (measurable_snd.comp (hpi 2)) (measurable_snd.comp (hpi 1))).inter
        ((measurableSet_le_fun' (measurable_fst.comp (hpi 3)) (measurable_fst.comp (hpi 0))).inter
          (measurableSet_le_fun' (measurable_snd.comp (hpi 3)) (measurable_snd.comp (hpi 1)))))
  unfold fourEventScore
  exact (((measurable_const.indicator hI1).add
      (measurable_const.mul (measurable_const.indicator hI3))).sub
    (measurable_const.mul (measurable_const.indicator hI2))).sub measurable_const

private theorem abs_fourEventScore_le' {α : Type*} [LE α] (v : Fin 4 → α × α) :
    |fourEventScore v| ≤ 3 := by
  unfold fourEventScore
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num

private theorem integral_fourEventScore' (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    (∫ v, fourEventScore v ∂(Measure.pi fun _ : Fin 4 => ν)) = fourEventStat ν := by
  have h1 := (fourEventEmpirical_hoeffding ν 1 (by omega) 0 le_rfl).1
  have hmp : MeasurePreserving (fun (s : Fin (4 * 1) → ℝ × ℝ) => groupSlice (0 : Fin 1) s)
      (Measure.pi fun _ : Fin (4 * 1) => ν) (Measure.pi fun _ : Fin 4 => ν) := by
    have hb := measurePreserving_block' ν 1
    exact (measurePreserving_eval (fun _ : Fin 1 => Measure.pi fun _ : Fin 4 => ν) 0).comp hb
  have hmap := integral_map (μ := Measure.pi fun _ : Fin (4 * 1) => ν)
    (φ := fun s => groupSlice (0 : Fin 1) s)
    hmp.measurable.aemeasurable measurable_fourEventScore'.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  simpa only [fourEventEmpirical, Fin.sum_univ_one, Nat.cast_one, div_one] using h1

private theorem integral_fourEventSymmScore' (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    (∫ v, fourEventSymmScore v ∂(Measure.pi fun _ : Fin 4 => ν)) = fourEventStat ν := by
  let P4 := Measure.pi fun _ : Fin 4 => ν
  have hint : ∀ e : Equiv.Perm (Fin 4),
      Integrable (fun v : Fin 4 → ℝ × ℝ => fourEventScore (v ∘ e)) P4 :=
    fun e => Integrable.of_bound
      (measurable_fourEventScore'.comp
        (measurePreserving_perm_pi ν e).measurable).aestronglyMeasurable 3
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact abs_fourEventScore_le' (v ∘ e))
  have heq : ∀ e : Equiv.Perm (Fin 4), (∫ v, fourEventScore (v ∘ e) ∂P4) = fourEventStat ν := by
    intro e
    have hmp := measurePreserving_perm_pi ν e
    have h := integral_map (μ := P4) (φ := fun v => v ∘ e) hmp.measurable.aemeasurable
      measurable_fourEventScore'.aestronglyMeasurable
    rw [hmp.map_eq, integral_fourEventScore' ν] at h
    exact h.symm
  unfold fourEventSymmScore
  rw [integral_div, integral_finsetSum _ fun e _ => hint e]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial, nsmul_eq_mul]
  norm_num

theorem twoValued_orderOnly_and_bergsmaDassios_explicit_hoeffding
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)]
    (m : ℕ) (hm : 0 < m) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ((∫ s, orderOnlyTwoValuedEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) =
        orderOnlyTwoValuedStat ν ∧
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} ≤
        2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ∧
      (Real.log (2 / δ) / (288 * ε ^ 2) ≤ (m : ℝ) →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} ≤ δ ∧
        (ν = (ν.map Prod.fst).prod (ν.map Prod.snd) →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | ε ≤ orderOnlyTwoValuedEmpirical m s} ≤ δ) ∧
        (2 * ε ≤ orderOnlyTwoValuedStat ν →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | orderOnlyTwoValuedEmpirical m s < ε} ≤ δ))) ∧
    ((∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
        fourEventSymmScore v = 1 / 18 ∨ fourEventSymmScore v = -1 / 36) ∧
      (∫ s, fourEventSymmEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) =
        fourEventStat ν ∧
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} ≤
        2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ∧
      (Real.log (2 / δ) / (288 * ε ^ 2) ≤ (m : ℝ) →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} ≤ δ ∧
        (ν = (ν.map Prod.fst).prod (ν.map Prod.snd) →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | ε ≤ fourEventSymmEmpirical m s} ≤ δ) ∧
        (2 * ε ≤ fourEventStat ν →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | fourEventSymmEmpirical m s < ε} ≤ δ))) ∧
    (25 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |fourEventEmpirical m s - fourEventStat ν|} ≤ δ) := by
  have htv_b : ∀ v : Fin 4 → ℝ × ℝ, |orderOnlyTwoValuedScore v| ≤ 3 := fun v => by
    unfold orderOnlyTwoValuedScore; split_ifs <;> norm_num
  have htv_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
      orderOnlyTwoValuedScore v ∈ Set.Icc (-1 / 36 : ℝ) (1 / 18) :=
    ae_of_all _ fun v => by unfold orderOnlyTwoValuedScore; split_ifs <;> constructor <;> norm_num
  have hH1 := twoValued_generic_hoeffding ν orderOnlyTwoValuedScore
    measurable_orderOnlyTwoValuedScore htv_b htv_ae m hm ε hε.le
  have hsymm_m : Measurable (fourEventSymmScore (α := ℝ)) :=
    (Finset.measurable_fun_sum Finset.univ fun e _ =>
      measurable_fourEventScore'.comp (measurePreserving_perm_pi ν e).measurable).div_const 24
  have hsymm_b : ∀ v : Fin 4 → ℝ × ℝ, |fourEventSymmScore v| ≤ 3 := fun v => by
    unfold fourEventSymmScore
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
    have h1 : |∑ e : Equiv.Perm (Fin 4), fourEventScore (v ∘ e)| ≤
        ∑ e : Equiv.Perm (Fin 4), |fourEventScore (v ∘ e)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ e : Equiv.Perm (Fin 4), |fourEventScore (v ∘ e)|) ≤
        ∑ _e : Equiv.Perm (Fin 4), (3 : ℝ) :=
      Finset.sum_le_sum fun e _ => abs_fourEventScore_le' (v ∘ e)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial, nsmul_eq_mul] at h2
    norm_num at h2
    linarith
  have hsymm_2val : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
      fourEventSymmScore v = 1 / 18 ∨ fourEventSymmScore v = -1 / 36 := by
    filter_upwards [pi_fin4_no_cdf_ties_ae' ν] with v hv
    refine fourEventSymmScore_twoValued_of_tieFree v fun i j hij => ?_
    have hne := hv i j hij
    exact ⟨fun h => hne.1 (congrArg _ h), fun h => hne.2 (congrArg _ h)⟩
  have hsymm_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
      fourEventSymmScore v ∈ Set.Icc (-1 / 36 : ℝ) (1 / 18) := by
    filter_upwards [hsymm_2val] with v hv
    rcases hv with h | h <;> rw [h] <;> constructor <;> norm_num
  have hH2 := twoValued_generic_hoeffding ν fourEventSymmScore hsymm_m hsymm_b hsymm_ae m hm ε hε.le
  rw [integral_fourEventSymmScore' ν] at hH2
  refine ⟨⟨hH1.1, hH1.2, ?_⟩, ⟨hsymm_2val, hH2.1, hH2.2, ?_⟩, ?_⟩
  · intro hm_ge
    have hbd : 2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ≤ δ :=
      exp_hoeffding_le_delta (by norm_num : (0 : ℝ) < 288) hε hδ hm_ge
    have htwo : (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} ≤ δ :=
      hH1.2.trans hbd
    refine ⟨htwo, ?_, ?_⟩
    · intro hindep
      have h0 : orderOnlyTwoValuedStat ν = 0 := by
        have hT2 := orderOnly_fourEvent_atomless_marginals_zero_iff_indep ν
        have hstat0 : orderOnlyFourEventStat ν = 0 := hT2.2.2.2.2 hindep
        linarith [hT2.2.1]
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | ε ≤ orderOnlyTwoValuedEmpirical m s} ⊆
          {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [h0, sub_zero]
        exact hs.trans (le_abs_self _)
      exact (measureReal_mono hsub).trans htwo
    · intro hgap
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | orderOnlyTwoValuedEmpirical m s < ε} ⊆
          {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [abs_sub_comm]
        exact (by linarith : ε ≤ orderOnlyTwoValuedStat ν - orderOnlyTwoValuedEmpirical m s).trans
          (le_abs_self _)
      exact (measureReal_mono hsub).trans htwo
  · intro hm_ge
    have hbd : 2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ≤ δ :=
      exp_hoeffding_le_delta (by norm_num : (0 : ℝ) < 288) hε hδ hm_ge
    have htwo : (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} ≤ δ :=
      hH2.2.trans hbd
    refine ⟨htwo, ?_, ?_⟩
    · intro hindep
      have h0 : fourEventStat ν = 0 :=
        (fourEventStat_atomless_zero_iff_indep ν).2.2.2.2 hindep
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | ε ≤ fourEventSymmEmpirical m s} ⊆
          {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [h0, sub_zero]
        exact hs.trans (le_abs_self _)
      exact (measureReal_mono hsub).trans htwo
    · intro hgap
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | fourEventSymmEmpirical m s < ε} ⊆
          {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [abs_sub_comm]
        exact (by linarith : ε ≤ fourEventStat ν - fourEventSymmEmpirical m s).trans
          (le_abs_self _)
      exact (measureReal_mono hsub).trans htwo
  · intro hm_ge
    have hm_ge' : Real.log (2 / δ) / ((2 / 25 : ℝ) * ε ^ 2) ≤ (m : ℝ) := by
      have heq : Real.log (2 / δ) / ((2 / 25 : ℝ) * ε ^ 2) =
          25 * Real.log (2 / δ) / (2 * ε ^ 2) := by ring
      rw [heq]; exact hm_ge
    have hbd : 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) ≤ δ := by
      have h := exp_hoeffding_le_delta (by norm_num : (0 : ℝ) < 2 / 25) hε hδ hm_ge'
      have heq : -(2 / 25 : ℝ) * (m : ℝ) * ε ^ 2 = -2 * (m : ℝ) * ε ^ 2 / 25 := by ring
      rwa [heq] at h
    exact (fourEventEmpirical_hoeffding ν m hm ε hε.le).2.trans hbd

private theorem fin4_unitInterval_two_le_one (a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Measure.pi fun _ : Fin 4 => (volume : Measure I)).real
      {y : Fin 4 → I | y b ≤ y a ∧ y c ≤ y a} = 1 / 3 := by
  let P4 := Measure.pi fun _ : Fin 4 => (volume : Measure I)
  obtain ⟨d, hda, hdb, hdc⟩ : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    have hne : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).Nonempty := by
      rw [← Finset.card_pos]
      have hcard : ({a, b, c} : Finset (Fin 4)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) {a, b, c}
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsub
      omega
    obtain ⟨d, hd⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  have huniq : ∀ i : Fin 4, i ≠ a → i ≠ b → i ≠ c → i = d := by
    intro i h1 h2 h3
    have ha : a.val < 4 := a.isLt
    have hb : b.val < 4 := b.isLt
    have hc : c.val < 4 := c.isLt
    have hd : d.val < 4 := d.isLt
    have hi : i.val < 4 := i.isLt
    have h1' : i.val ≠ a.val := fun h => h1 (Fin.ext h)
    have h2' : i.val ≠ b.val := fun h => h2 (Fin.ext h)
    have h3' : i.val ≠ c.val := fun h => h3 (Fin.ext h)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hda' : d.val ≠ a.val := fun h => hda (Fin.ext h)
    have hdb' : d.val ≠ b.val := fun h => hdb (Fin.ext h)
    have hdc' : d.val ≠ c.val := fun h => hdc (Fin.ext h)
    exact Fin.ext (by omega)
  let e : (Fin 4 → I) ≃ᵐ I × I × I × I :=
    { toFun := fun y => (y a, y b, y c, y d)
      invFun := fun t i =>
        if i = a then t.1 else if i = b then t.2.1 else if i = c then t.2.2.1 else t.2.2.2
      left_inv := fun y => by
        funext i
        by_cases h1 : i = a
        · subst h1; simp
        · by_cases h2 : i = b
          · subst h2; simp [h1]
          · by_cases h3 : i = c
            · subst h3; simp [h1, h2]
            · have h4 : i = d := huniq i h1 h2 h3
              subst h4; simp [h1, h2, h3]
      right_inv := fun ⟨t0, t1, t2, t3⟩ => by
        simp [hab.symm, hac.symm, hbc.symm, hda, hdb, hdc]
      measurable_toFun :=
        (measurable_pi_apply a).prodMk
          ((measurable_pi_apply b).prodMk
            ((measurable_pi_apply c).prodMk (measurable_pi_apply d)))
      measurable_invFun := by
        refine Measurable.of_eval fun i => ?_
        change Measurable fun t : I × I × I × I =>
          if i = a then t.1 else if i = b then t.2.1
          else if i = c then t.2.2.1 else t.2.2.2
        by_cases h1 : i = a
        · have heq : (fun t : I × I × I × I =>
              if i = a then t.1 else if i = b then t.2.1
              else if i = c then t.2.2.1 else t.2.2.2) = fun t => t.1 := by
            funext t; split_ifs; rfl
          rw [heq]; exact measurable_fst
        · by_cases h2 : i = b
          · have heq : (fun t : I × I × I × I =>
                if i = a then t.1 else if i = b then t.2.1
                else if i = c then t.2.2.1 else t.2.2.2) = fun t => t.2.1 := by
              funext t; split_ifs; rfl
            rw [heq]; exact measurable_fst.comp measurable_snd
          · by_cases h3 : i = c
            · have heq : (fun t : I × I × I × I =>
                  if i = a then t.1 else if i = b then t.2.1
                  else if i = c then t.2.2.1 else t.2.2.2) = fun t => t.2.2.1 := by
                funext t; split_ifs; rfl
              rw [heq]; exact measurable_fst.comp (measurable_snd.comp measurable_snd)
            · have heq : (fun t : I × I × I × I =>
                  if i = a then t.1 else if i = b then t.2.1
                  else if i = c then t.2.2.1 else t.2.2.2) = fun t => t.2.2.2 := by
                funext t; split_ifs; rfl
              rw [heq]; exact measurable_snd.comp (measurable_snd.comp measurable_snd) }
  let V : Measure I := volume
  have hsymm : MeasurePreserving e.symm (V.prod (V.prod (V.prod V))) P4 := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [e.symm.map_apply]
    have hpre : e.symm ⁻¹' Set.univ.pi s = s a ×ˢ (s b ×ˢ (s c ×ˢ s d)) := by
      ext ⟨t0, t1, t2, t3⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using h a
        · simpa [hab.symm] using h b
        · simpa [hac.symm, hbc.symm] using h c
        · simpa [hda, hdb, hdc] using h d
      · rintro ⟨ha, hb, hc, hd⟩ i
        by_cases h1 : i = a
        · subst h1; simpa using ha
        · by_cases h2 : i = b
          · subst h2; simpa [h1] using hb
          · by_cases h3 : i = c
            · subst h3; simpa [h1, h2] using hc
            · have h4 : i = d := huniq i h1 h2 h3
              subst h4; simpa [h1, h2, h3] using hd
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    let p : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.1 (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val] at hij
        · rfl
        · exact (hab hij).elim
        · exact (hac hij).elim
        · exact (hda hij.symm).elim
        · exact (hab hij.symm).elim
        · rfl
        · exact (hbc hij).elim
        · exact (hdb hij.symm).elim
        · exact (hac hij.symm).elim
        · exact (hbc hij.symm).elim
        · rfl
        · exact (hdc hij.symm).elim
        · exact (hda hij).elim
        · exact (hdb hij).elim
        · exact (hdc hij).elim
        · rfl))
    have hpe : (∏ i : Fin 4, V (s i)) = ∏ i : Fin 4, V (s (p i)) :=
      (Fintype.prod_equiv p (fun i => V (s (p i))) (fun i => V (s i)) fun _ => rfl).symm
    have hp0 : p 0 = a := rfl
    have hp1 : p 1 = b := rfl
    have hp2 : p 2 = c := rfl
    have hp3 : p 3 = d := rfl
    rw [hpe, Fin.prod_univ_four, hp0, hp1, hp2, hp3]
    simp only [mul_assoc]
  have hmp : MeasurePreserving e P4 (V.prod (V.prod (V.prod V))) := hsymm.symm e.symm
  let S : Set (I × I × I × I) := {t | t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1}
  have hS : MeasurableSet S :=
    (measurableSet_le_fun' (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_le_fun'
        (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_fst)
  have hpre : {y : Fin 4 → I | y b ≤ y a ∧ y c ≤ y a} = e ⁻¹' S := rfl
  have hmeas : P4 {y : Fin 4 → I | y b ≤ y a ∧ y c ≤ y a} =
      ∫⁻ x : I, ENNReal.ofReal ((x : ℝ) ^ 2) ∂V := by
    rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    have hsec : Prod.mk x ⁻¹' S = Set.Iic x ×ˢ (Set.Iic x ×ˢ Set.univ) := by
      ext ⟨u, v, w⟩; simp [S]
    rw [hsec, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      unitInterval.volume_Iic, sq, ENNReal.ofReal_mul x.property.1]
  rw [measureReal_def, hmeas,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (continuous_subtypeVal.pow 2).aestronglyMeasurable,
    integral_unitInterval_sq']

theorem orderOnly_witnesses_and_controls :
    (∀ a b : I × I,
      causalComparable a b ↔
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event a)
          (MyrheimMeyerTwoDimensional.event b) ∨
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event b)
          (MyrheimMeyerTwoDimensional.event a)) ∧
    (∀ a b : ℝ × ℝ,
      compSign a.swap b.swap = compSign a b ∧
      compSign (-a.1, -a.2) (-b.1, -b.2) = compSign a b) ∧
    (∀ v : Fin 4 → ℝ × ℝ,
      (orderOnlyTwoValuedScore v = 1 / 18 ∨ orderOnlyTwoValuedScore v = -1 / 36) ∧
      (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) / 24 =
        16 * orderOnlyTwoValuedScore v) ∧
    (orderOnlyFourEventStat unitSquareUniform = 0 ∧
      orderOnlyTwoValuedStat unitSquareUniform = 0 ∧
      sixPatternStat unitSquareUniform = 11 / 24) ∧
    (orderOnlyFourEventStat diagonalCopula = 8 / 9 ∧
      orderOnlyTwoValuedStat diagonalCopula = 1 / 18 ∧
      kendallTau diagonalCopula = 1 ∧
      sixPatternStat diagonalCopula = 1) ∧
    ((∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (1 + u * v) ^ 3 * conformalGaussCurvature curvedConformalFactor (u, v) = -2 ∧
        conformalGaussCurvature curvedConformalFactor (u, v) ≠ 0) ∧
      0 < orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 curvedConformalFactor)) ∧
    ((∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        conformalGaussCurvature reparametrizedFlatFactor (u, v) = 0) ∧
      orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor) = 0) ∧
    (0 < orderOnlyFourEventStat flatHalfDiamondMeasure) ∧
    (IsProbabilityMeasure lineAtomicProductMeasure ∧
      NoAtoms lineAtomicProductMeasure ∧
      NoAtoms (lineAtomicProductMeasure.map Prod.snd) ∧
      (lineAtomicProductMeasure.map Prod.fst) {0} = 1 ∧
      lineAtomicProductMeasure =
        (lineAtomicProductMeasure.map Prod.fst).prod
          (lineAtomicProductMeasure.map Prod.snd) ∧
      orderOnlyFourEventStat lineAtomicProductMeasure = 8 / 9 ∧
      fourEventStat lineAtomicProductMeasure = 2 / 9) := by
  have hw := fourEventStat_witnesses_and_controls
  have h1 : ∀ a b : I × I,
      causalComparable a b ↔
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event a)
          (MyrheimMeyerTwoDimensional.event b) ∨
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event b)
          (MyrheimMeyerTwoDimensional.event a) := fun a b => by
    simp only [causalComparable, MyrheimMeyerTwoDimensional.event_precedes_iff]
  have h2 : ∀ a b : ℝ × ℝ,
      compSign a.swap b.swap = compSign a b ∧
      compSign (-a.1, -a.2) (-b.1, -b.2) = compSign a b := by
    intro a b
    constructor
    · by_cases hc : causalComparable a b
      · have hc' : causalComparable a.swap b.swap := by
          unfold causalComparable at hc ⊢; simp only [Prod.fst_swap, Prod.snd_swap]; tauto
        simp only [compSign, hc, hc', ↓reduceIte]
      · have hc' : ¬ causalComparable a.swap b.swap := by
          intro h; apply hc; unfold causalComparable at h ⊢
          simp only [Prod.fst_swap, Prod.snd_swap] at h; tauto
        simp only [compSign, hc, hc', ↓reduceIte]
    · by_cases hc : causalComparable a b
      · have hc' : causalComparable (-a.1, -a.2) (-b.1, -b.2) := by
          unfold causalComparable at hc ⊢; simp only [neg_le_neg_iff]; tauto
        simp only [compSign, hc, hc', ↓reduceIte]
      · have hc' : ¬ causalComparable (-a.1, -a.2) (-b.1, -b.2) := by
          intro h; apply hc; unfold causalComparable at h ⊢
          simp only [neg_le_neg_iff] at h; tauto
        simp only [compSign, hc, hc', ↓reduceIte]
  have h3 : ∀ v : Fin 4 → ℝ × ℝ,
      (orderOnlyTwoValuedScore v = 1 / 18 ∨ orderOnlyTwoValuedScore v = -1 / 36) ∧
      (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) / 24 =
        16 * orderOnlyTwoValuedScore v := by
    intro v
    refine ⟨?_, sum_orderCycleScore_perm4 v⟩
    unfold orderOnlyTwoValuedScore
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h4 : orderOnlyFourEventStat unitSquareUniform = 0 ∧
      orderOnlyTwoValuedStat unitSquareUniform = 0 ∧
      sixPatternStat unitSquareUniform = 11 / 24 := by
    have hX : unitSquareUniform.map Prod.fst = (volume : Measure I) := by
      rw [unitSquareUniform, Measure.volume_eq_prod]; exact Measure.fst_prod
    have hY : unitSquareUniform.map Prod.snd = (volume : Measure I) := by
      rw [unitSquareUniform, Measure.volume_eq_prod]; exact Measure.snd_prod
    have hT1 := orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform unitSquareUniform hX hY
    have hT3 := crudele_dukes_noel_six_pattern_corollary unitSquareUniform hX hY
    have hord0 : orderOnlyFourEventStat unitSquareUniform = 0 := hT1.2.2.2.2 rfl
    have htv0 : orderOnlyTwoValuedStat unitSquareUniform = 0 := by linarith [hT1.1]
    exact ⟨hord0, htv0, hT3.2.2.2 rfl⟩
  have h5 : orderOnlyFourEventStat diagonalCopula = 8 / 9 ∧
      orderOnlyTwoValuedStat diagonalCopula = 1 / 18 ∧
      kendallTau diagonalCopula = 1 ∧
      sixPatternStat diagonalCopula = 1 := by
    have hX := hw.1.1
    have hY := hw.1.2.1
    have : IsProbabilityMeasure diagonalCopula := isProb_of_map_fst hX
    have hdm : Measurable (fun x : I => (x, x)) := measurable_id.prodMk measurable_id
    have hdiag_comp : ∀ x y : I, compSign (x, x) (y, y) = 1 := fun x y => by
      unfold compSign causalComparable
      have h : (x ≤ y ∧ x ≤ y) ∨ (y ≤ x ∧ y ≤ x) := by
        rcases le_total x y with hxy | hyx
        · exact Or.inl ⟨hxy, hxy⟩
        · exact Or.inr ⟨hyx, hyx⟩
      simp only [h, ↓reduceIte]
    have hord : orderOnlyFourEventStat diagonalCopula = 8 / 9 := by
      have hpi : (Measure.pi fun _ : Fin 4 => (volume : Measure I)).map
          (fun (x : Fin 4 → I) (i : Fin 4) => (x i, x i)) =
          Measure.pi fun _ : Fin 4 => diagonalCopula :=
        Measure.pi_map_pi (fun _ => hdm.aemeasurable)
      have hm : Measurable (fun (x : Fin 4 → I) (i : Fin 4) => (x i, x i)) :=
        Measurable.of_eval fun i => hdm.comp (measurable_pi_apply i)
      unfold orderOnlyFourEventStat
      rw [← hpi, integral_map hm.aemeasurable measurable_orderCycleScore.aestronglyMeasurable]
      have hconst : (fun x : Fin 4 → I => orderCycleScore (fun i => (x i, x i))) =
          fun _ => (8 / 9 : ℝ) := by
        funext x; unfold orderCycleScore; simp only [hdiag_comp]; norm_num
      rw [hconst, integral_const, probReal_univ, one_smul]
    have htv : orderOnlyTwoValuedStat diagonalCopula = 1 / 18 := by
      have h16 := orderOnlyFourEventStat_eq_sixteen_mul_twoValued diagonalCopula
      linarith
    have hken : kendallTau diagonalCopula = 1 := by
      unfold kendallTau diagonalCopula
      rw [Measure.map_prod_map _ _ hdm hdm,
        integral_map (hdm.prodMap hdm).aemeasurable
          (measurable_compSign_comp measurable_fst measurable_snd).aestronglyMeasurable]
      have hconst : (fun x : I × I =>
          compSign (Prod.map (fun t : I => (t, t)) (fun t : I => (t, t)) x).1
            (Prod.map (fun t : I => (t, t)) (fun t : I => (t, t)) x).2) = fun _ => (1 : ℝ) := by
        funext x; exact hdiag_comp x.1 x.2
      rw [hconst, integral_const, probReal_univ, one_smul]
    have hsix : sixPatternStat diagonalCopula = 1 := by
      have hid := sixPatternStat_identity diagonalCopula
      rw [hord, hken] at hid
      linarith
    exact ⟨hord, htv, hken, hsix⟩
  have h6 : (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (1 + u * v) ^ 3 * conformalGaussCurvature curvedConformalFactor (u, v) = -2 ∧
        conformalGaussCurvature curvedConformalFactor (u, v) ≠ 0) ∧
      0 < orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 curvedConformalFactor) := by
    obtain ⟨hcont, hsmooth, hpos, hmix, _⟩ := hw.2.2.1
    have hK : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (1 + u * v) ^ 3 * conformalGaussCurvature curvedConformalFactor (u, v) = -2 ∧
        conformalGaussCurvature curvedConformalFactor (u, v) ≠ 0 := by
      intro u hu v hv
      have hpos_uv : 0 < 1 + u * v :=
        hpos (u, v) ⟨Set.Ioo_subset_Icc_self hu, Set.Ioo_subset_Icc_self hv⟩
      have hm := hmix u hu v hv
      have heq : (1 + u * v) ^ 3 * conformalGaussCurvature curvedConformalFactor (u, v) = -2 := by
        unfold conformalGaussCurvature curvedConformalFactor
        have hne : 1 + u * v ≠ 0 := hpos_uv.ne'
        calc
          (1 + u * v) ^ 3 * (-(2 / (1 + u * v)) * nullLogMixedDeriv curvedConformalFactor (u, v))
              = -2 * ((1 + u * v) ^ 2 * nullLogMixedDeriv curvedConformalFactor (u, v)) := by
                field_simp [hne]
          _ = -2 := by rw [hm]; ring
      refine ⟨heq, fun h0 => ?_⟩
      rw [h0, mul_zero] at heq
      norm_num at heq
    have hT4 := orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature 0 1 0 1
      zero_lt_one zero_lt_one curvedConformalFactor hcont hpos hsmooth
    have : IsProbabilityMeasure (conformalRectMeasure 0 1 0 1 curvedConformalFactor) := hT4.1
    obtain ⟨hnoX, hnoY⟩ := conformalRectMeasure_noAtoms 0 1 0 1 zero_lt_one zero_lt_one
      curvedConformalFactor hcont hpos
    have hnn := (orderOnly_fourEvent_atomless_marginals_zero_iff_indep
      (conformalRectMeasure 0 1 0 1 curvedConformalFactor)).2.2.1
    have hne0 :
        orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 curvedConformalFactor) ≠ 0 := by
      intro h0
      have hall0 := hT4.2.2.1 h0
      exact (hK (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).2
        (hall0 (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩)
    exact ⟨hK, lt_of_le_of_ne hnn hne0.symm⟩
  have h7 : (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        conformalGaussCurvature reparametrizedFlatFactor (u, v) = 0) ∧
      orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor) = 0 := by
    obtain ⟨hcont, hsmooth, hpos, _, hflat, _⟩ := hw.2.2.2.1
    have hK0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        conformalGaussCurvature reparametrizedFlatFactor (u, v) = 0 := fun u hu v hv => by
      unfold conformalGaussCurvature
      rw [hflat u hu v hv, mul_zero]
    have hT4 := orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature 0 1 0 1
      zero_lt_one zero_lt_one reparametrizedFlatFactor hcont hpos hsmooth
    exact ⟨hK0, hT4.2.2.2 hK0⟩
  have h8 : 0 < orderOnlyFourEventStat flatHalfDiamondMeasure := by
    obtain ⟨hprob, hnoX, hnoY, hpos⟩ := hw.2.1
    have hT2 := orderOnly_fourEvent_atomless_marginals_zero_iff_indep flatHalfDiamondMeasure
    have hD2 := fourEventStat_atomless_zero_iff_indep flatHalfDiamondMeasure
    have hne0 : orderOnlyFourEventStat flatHalfDiamondMeasure ≠ 0 := by
      intro h0
      have hindep := hT2.2.2.2.1 h0
      have hdia0 := hD2.2.2.1.2 hindep
      linarith
    exact lt_of_le_of_ne hT2.2.2.1 hne0.symm
  have h9 : IsProbabilityMeasure lineAtomicProductMeasure ∧
      NoAtoms lineAtomicProductMeasure ∧
      NoAtoms (lineAtomicProductMeasure.map Prod.snd) ∧
      (lineAtomicProductMeasure.map Prod.fst) {0} = 1 ∧
      lineAtomicProductMeasure =
        (lineAtomicProductMeasure.map Prod.fst).prod
          (lineAtomicProductMeasure.map Prod.snd) ∧
      orderOnlyFourEventStat lineAtomicProductMeasure = 8 / 9 ∧
      fourEventStat lineAtomicProductMeasure = 2 / 9 := by
    have hunif_prob : IsProbabilityMeasure uniform01Real := by
      refine ⟨?_⟩
      rw [uniform01Real, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    have hunif_noAtoms : NoAtoms uniform01Real := by
      refine noAtoms_of_nullSingleton_real' fun y => ?_
      have hle : uniform01Real {y} ≤ (volume : Measure ℝ) {y} :=
        Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) {y}
      rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle
      exact hle
    have hprob : IsProbabilityMeasure lineAtomicProductMeasure := by
      unfold lineAtomicProductMeasure; infer_instance
    have hfst : lineAtomicProductMeasure.map Prod.fst = Measure.dirac (0 : ℝ) := by
      unfold lineAtomicProductMeasure; exact Measure.fst_prod
    have hsnd : lineAtomicProductMeasure.map Prod.snd = uniform01Real := by
      unfold lineAtomicProductMeasure; exact Measure.snd_prod
    have hnoAtoms_line : NoAtoms lineAtomicProductMeasure := by
      rw [noAtoms_iff_forall_exists]
      intro s hs hpos
      have hsec_eq : ∀ t : Set (ℝ × ℝ), MeasurableSet t →
          lineAtomicProductMeasure t = uniform01Real (Prod.mk (0 : ℝ) ⁻¹' t) := by
        intro t ht
        rw [lineAtomicProductMeasure, Measure.prod_apply ht, lintegral_dirac' _
          (measurable_measure_prodMk_left ht)]
      have hA_m : MeasurableSet (Prod.mk (0 : ℝ) ⁻¹' s) :=
        (measurable_const.prodMk measurable_id) hs
      rw [hsec_eq s hs] at hpos
      obtain ⟨u, hu_sub, hu_m, hu_pos, hu_lt⟩ :=
        (noAtoms_iff_forall_exists.1 hunif_noAtoms) _ hA_m hpos
      refine ⟨s ∩ Prod.snd ⁻¹' u, Set.inter_subset_left, hs.inter (measurable_snd hu_m), ?_, ?_⟩
      · have hpre : Prod.mk (0 : ℝ) ⁻¹' (s ∩ Prod.snd ⁻¹' u) = u := by
          ext y
          simp only [Set.mem_preimage, Set.mem_inter_iff]
          exact ⟨fun h => h.2, fun hy => ⟨hu_sub hy, hy⟩⟩
        rw [hsec_eq _ (hs.inter (measurable_snd hu_m)), hpre]
        exact hu_pos
      · have hpre : Prod.mk (0 : ℝ) ⁻¹' (s ∩ Prod.snd ⁻¹' u) = u := by
          ext y
          simp only [Set.mem_preimage, Set.mem_inter_iff]
          exact ⟨fun h => h.2, fun hy => ⟨hu_sub hy, hy⟩⟩
        rw [hsec_eq _ (hs.inter (measurable_snd hu_m)), hsec_eq s hs, hpre]
        exact hu_lt
    have hfst0 : (lineAtomicProductMeasure.map Prod.fst) {0} = 1 := by
      rw [hfst, Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl]
      rfl
    have hprod : lineAtomicProductMeasure =
        (lineAtomicProductMeasure.map Prod.fst).prod (lineAtomicProductMeasure.map Prod.snd) := by
      rw [hfst, hsnd]; rfl
    have hmap_I : (volume : Measure I).map (fun y : I => ((0 : ℝ), (y : ℝ))) =
        lineAtomicProductMeasure := by
      have hm : Measurable (fun y : I => ((0 : ℝ), (y : ℝ))) :=
        measurable_const.prodMk measurable_subtypeVal
      have hs_coe : Measurable (Subtype.val : I → ℝ) := measurable_subtypeVal
      ext s hs
      rw [Measure.map_apply hm hs, lineAtomicProductMeasure, Measure.prod_apply hs,
        lintegral_dirac' _ (measurable_measure_prodMk_left hs), uniform01Real,
        ← unitInterval.measurePreserving_subtypeVal.map_eq,
        Measure.map_apply hs_coe (measurable_prodMk_left hs)]
      rfl
    have hm_line : Measurable (fun y : I => ((0 : ℝ), (y : ℝ))) :=
      measurable_const.prodMk measurable_subtypeVal
    have hpi_line : (Measure.pi fun _ : Fin 4 => (volume : Measure I)).map
        (fun (y : Fin 4 → I) (i : Fin 4) => ((0 : ℝ), (y i : ℝ))) =
        Measure.pi fun _ : Fin 4 => lineAtomicProductMeasure := by
      rw [← hmap_I]
      exact Measure.pi_map_pi (fun _ => hm_line.aemeasurable)
    have hm_pi : Measurable (fun (y : Fin 4 → I) (i : Fin 4) => ((0 : ℝ), (y i : ℝ))) :=
      Measurable.of_eval fun i => hm_line.comp (measurable_pi_apply i)
    have hord_line : orderOnlyFourEventStat lineAtomicProductMeasure = 8 / 9 := by
      unfold orderOnlyFourEventStat
      rw [← hpi_line,
        integral_map hm_pi.aemeasurable measurable_orderCycleScore.aestronglyMeasurable]
      have hconst : (fun y : Fin 4 → I => orderCycleScore (fun i => ((0 : ℝ), (y i : ℝ)))) =
          fun _ => (8 / 9 : ℝ) := by
        funext y
        have hcomp : ∀ a b : I, compSign ((0 : ℝ), (a : ℝ)) ((0 : ℝ), (b : ℝ)) = 1 := fun a b => by
          unfold compSign causalComparable
          have h : ((0 : ℝ) ≤ 0 ∧ (a : ℝ) ≤ b) ∨ ((0 : ℝ) ≤ 0 ∧ (b : ℝ) ≤ a) := by
            rcases le_total (a : ℝ) (b : ℝ) with hab | hba
            · exact Or.inl ⟨le_rfl, hab⟩
            · exact Or.inr ⟨le_rfl, hba⟩
          simp only [h, ↓reduceIte]
        unfold orderCycleScore
        simp only [hcomp]
        norm_num
      rw [hconst, integral_const, probReal_univ, one_smul]
    have hfour_line : fourEventStat lineAtomicProductMeasure = 2 / 9 := by
      have hpi4 : ∀ i : Fin 4, Measurable (fun v : Fin 4 → ℝ × ℝ => v i) := fun i =>
        measurable_pi_apply i
      have hmI1 : MeasurableSet (patternI1 (α := ℝ)) :=
        (measurableSet_le_fun' (measurable_fst.comp (hpi4 1)) (measurable_fst.comp (hpi4 0))).inter
          ((measurableSet_le_fun' (measurable_snd.comp (hpi4 1))
            (measurable_snd.comp (hpi4 0))).inter
            ((measurableSet_le_fun' (measurable_fst.comp (hpi4 2))
              (measurable_fst.comp (hpi4 0))).inter
              (measurableSet_le_fun' (measurable_snd.comp (hpi4 2))
                (measurable_snd.comp (hpi4 0)))))
      have hmI2 : MeasurableSet (patternI2 (α := ℝ)) :=
        (measurableSet_le_fun' (measurable_fst.comp (hpi4 1)) (measurable_fst.comp (hpi4 0))).inter
          ((measurableSet_le_fun' (measurable_snd.comp (hpi4 1))
            (measurable_snd.comp (hpi4 0))).inter
            ((measurableSet_le_fun' (measurable_fst.comp (hpi4 2))
              (measurable_fst.comp (hpi4 0))).inter
              (measurableSet_le_fun' (measurable_snd.comp (hpi4 3))
                (measurable_snd.comp (hpi4 0)))))
      have hmI3 : MeasurableSet (patternI3 (α := ℝ)) :=
        (measurableSet_le_fun' (measurable_fst.comp (hpi4 2)) (measurable_fst.comp (hpi4 0))).inter
          ((measurableSet_le_fun' (measurable_snd.comp (hpi4 2))
            (measurable_snd.comp (hpi4 1))).inter
            ((measurableSet_le_fun' (measurable_fst.comp (hpi4 3))
              (measurable_fst.comp (hpi4 0))).inter
              (measurableSet_le_fun' (measurable_snd.comp (hpi4 3))
                (measurable_snd.comp (hpi4 1)))))
      have hI1 : fourEventI1 lineAtomicProductMeasure = 1 / 3 := by
        unfold fourEventI1
        rw [← hpi_line, map_measureReal_apply hm_pi hmI1]
        have hpre : (fun (y : Fin 4 → I) (i : Fin 4) => ((0 : ℝ), (y i : ℝ))) ⁻¹' patternI1 =
            {y : Fin 4 → I | y 1 ≤ y 0 ∧ y 2 ≤ y 0} := by
          ext y
          simp only [Set.mem_preimage, patternI1, Set.mem_ofPred_eq, le_refl, true_and,
            Subtype.coe_le_coe]
        rw [hpre]
        exact fin4_unitInterval_two_le_one 0 1 2 (by decide) (by decide) (by decide)
      have hI2 : fourEventI2 lineAtomicProductMeasure = 1 / 3 := by
        unfold fourEventI2
        rw [← hpi_line, map_measureReal_apply hm_pi hmI2]
        have hpre : (fun (y : Fin 4 → I) (i : Fin 4) => ((0 : ℝ), (y i : ℝ))) ⁻¹' patternI2 =
            {y : Fin 4 → I | y 1 ≤ y 0 ∧ y 3 ≤ y 0} := by
          ext y
          simp only [Set.mem_preimage, patternI2, Set.mem_ofPred_eq, le_refl, true_and,
            Subtype.coe_le_coe]
        rw [hpre]
        exact fin4_unitInterval_two_le_one 0 1 3 (by decide) (by decide) (by decide)
      have hI3 : fourEventI3 lineAtomicProductMeasure = 1 / 3 := by
        unfold fourEventI3
        rw [← hpi_line, map_measureReal_apply hm_pi hmI3]
        have hpre : (fun (y : Fin 4 → I) (i : Fin 4) => ((0 : ℝ), (y i : ℝ))) ⁻¹' patternI3 =
            {y : Fin 4 → I | y 2 ≤ y 1 ∧ y 3 ≤ y 1} := by
          ext y
          simp only [Set.mem_preimage, patternI3, Set.mem_ofPred_eq, le_refl, true_and,
            Subtype.coe_le_coe]
        rw [hpre]
        exact fin4_unitInterval_two_le_one 1 2 3 (by decide) (by decide) (by decide)
      rw [fourEventStat, hI1, hI2, hI3]
      norm_num
    exact ⟨hprob, hnoAtoms_line, by rw [hsnd]; exact hunif_noAtoms, hfst0, hprod,
      hord_line, hfour_line⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

assert_pure_kernel orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform
assert_pure_kernel orderOnly_fourEvent_atomless_marginals_zero_iff_indep
assert_pure_kernel crudele_dukes_noel_six_pattern_corollary
assert_pure_kernel orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature
assert_pure_kernel twoValued_orderOnly_and_bergsmaDassios_explicit_hoeffding
assert_pure_kernel orderOnly_witnesses_and_controls

end PhysProof.Pregeometry.FourEventOrderOnlyTest
