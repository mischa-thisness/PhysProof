/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43SpectralSupport

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory

namespace OSReconstruction

@[simp] theorem castFinCLE_apply {a b : ℕ} (h : a = b)
    (x : Fin a → ℝ) (i : Fin b) :
    castFinCLE h x i = x ((finCongr h).symm i) := rfl

/-- Reindex an `NPointDomain` along an equality of its point count. -/
abbrev section43CastNPointCLE (d : ℕ) {a b : ℕ} (h : a = b) :
    NPointDomain d a ≃L[ℝ] NPointDomain d b :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin b => SpacetimeDim d) (finCongr h)

@[simp] theorem section43CastNPointCLE_apply
    (d : ℕ) {a b : ℕ} (h : a = b)
    (q : NPointDomain d a) (i : Fin b) :
    section43CastNPointCLE d h q i = q ((finCongr h).symm i) := rfl

/-- Left flat frequency block of a full `(n + r)`-point flat frequency. -/
def section43SplitLeftFlat (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    Fin (n * (d + 1)) → ℝ :=
  fun i =>
    let p := finProdFinEquiv.symm i;
    ξ (finProdFinEquiv (Fin.castAdd r p.1, p.2))

/-- Right flat frequency block of a full `(n + r)`-point flat frequency. -/
def section43SplitRightFlat (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    Fin (r * (d + 1)) → ℝ :=
  fun i =>
    let p := finProdFinEquiv.symm i;
    ξ (finProdFinEquiv (Fin.natAdd n p.1, p.2))

/-- Negative chronological reversal of an `n`-point flat frequency block. -/
def section43NegRevFlat (d n : ℕ) [NeZero d]
    (ξL : Fin (n * (d + 1)) → ℝ) :
    Fin (n * (d + 1)) → ℝ :=
  fun i =>
    let p := finProdFinEquiv.symm i;
    -(ξL (finProdFinEquiv (Fin.rev p.1, p.2)))

/-- The shifted Borchers-left cumulative-tail block.

For `q` in the full `(n + r)` cumulative-tail coordinates, this is
`q_n, q_{n-1}, ..., q_1`.  The `r > 0` hypothesis ensures the first index
`n` exists in the full block.
-/
def section43LeftBorchersBlock (d n r : ℕ) [NeZero d] (hr : 0 < r)
    (q : NPointDomain d (n + r)) : NPointDomain d n :=
  fun i μ => q ⟨n - i.val, by omega⟩ μ

@[simp] theorem section43SplitLeftFlat_apply
    (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ)
    (i : Fin n) (μ : Fin (d + 1)) :
    section43SplitLeftFlat d n r ξ (finProdFinEquiv (i, μ)) =
      ξ (finProdFinEquiv (Fin.castAdd r i, μ)) := by
  simp [section43SplitLeftFlat]

@[simp] theorem section43SplitRightFlat_apply
    (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ)
    (j : Fin r) (μ : Fin (d + 1)) :
    section43SplitRightFlat d n r ξ (finProdFinEquiv (j, μ)) =
      ξ (finProdFinEquiv (Fin.natAdd n j, μ)) := by
  simp [section43SplitRightFlat]

/-- Flat chronological reversal as an equivalence of flattened coordinates. -/
def section43FlatReverseEquiv (d n : ℕ) [NeZero d] :
    Fin (n * (d + 1)) ≃ Fin (n * (d + 1)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (d + 1)))).trans
      finProdFinEquiv)

/-- Flat chronological reversal as a continuous linear equivalence. -/
noncomputable def section43FlatReverseCLE (d n : ℕ) [NeZero d] :
    (Fin (n * (d + 1)) → ℝ) ≃L[ℝ] (Fin (n * (d + 1)) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ
    (section43FlatReverseEquiv d n)).toContinuousLinearEquiv

@[simp] theorem section43FlatReverseCLE_apply
    (d n : ℕ) [NeZero d]
    (x : Fin (n * (d + 1)) → ℝ) (i : Fin n) (μ : Fin (d + 1)) :
    section43FlatReverseCLE d n x (finProdFinEquiv (i, μ)) =
      x (finProdFinEquiv (Fin.rev i, μ)) := by
  simp [section43FlatReverseCLE, section43FlatReverseEquiv]

/-- The flat reversal preserves Lebesgue measure on finite-dimensional
coordinate space. -/
theorem section43FlatReverseCLE_measurePreserving
    (d n : ℕ) [NeZero d] :
    MeasureTheory.MeasurePreserving
      (section43FlatReverseCLE d n)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin (n * (d + 1)) → ℝ))
      MeasureTheory.volume := by
  convert
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (n * (d + 1)) => ℝ)
      (section43FlatReverseEquiv d n).symm) using 1
  ext x a
  change x (section43FlatReverseEquiv d n a) =
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n * (d + 1)) => ℝ)
      (section43FlatReverseEquiv d n).symm) x a
  rw [MeasurableEquiv.coe_piCongrLeft]
  simpa using
    (Equiv.piCongrLeft_apply_apply
      (fun _ : Fin (n * (d + 1)) => ℝ)
      (section43FlatReverseEquiv d n).symm x
      ((section43FlatReverseEquiv d n) a)).symm

/-- Pairing with a flat-reversed variable is the negative pairing against the
negative reversed frequency. -/
theorem section43FlatReverse_pair_eq_neg_negRevFlat_pair
    (d n : ℕ) [NeZero d]
    (x ξL : Fin (n * (d + 1)) → ℝ) :
    (∑ a : Fin (n * (d + 1)),
        (section43FlatReverseCLE d n x a : ℂ) * (ξL a : ℂ)) =
      -∑ a : Fin (n * (d + 1)),
        (x a : ℂ) * (section43NegRevFlat d n ξL a : ℂ) := by
  classical
  calc
    (∑ a : Fin (n * (d + 1)),
        (section43FlatReverseCLE d n x a : ℂ) * (ξL a : ℂ))
        = ∑ p : Fin n × Fin (d + 1),
            (x (finProdFinEquiv (Fin.rev p.1, p.2)) : ℂ) *
              (ξL (finProdFinEquiv p) : ℂ) := by
          rw [← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl ?_
          intro p _hp
          rw [section43FlatReverseCLE_apply]
    _ = ∑ p : Fin n × Fin (d + 1),
            (x (finProdFinEquiv p) : ℂ) *
              (ξL (finProdFinEquiv (Fin.rev p.1, p.2)) : ℂ) := by
          refine Finset.sum_bij
            (fun p (_hp : p ∈ (Finset.univ :
                Finset (Fin n × Fin (d + 1)))) =>
              (Fin.rev p.1, p.2)) ?hmem ?hinj ?hsurj ?hval
          · intro p _hp
            simp
          · intro a _ha b _hb h
            have h' : (Fin.rev a.1, a.2) = (Fin.rev b.1, b.2) := by
              simpa using h
            injection h' with hfst hsnd
            apply Prod.ext
            · exact Fin.rev_injective hfst
            · exact hsnd
          · intro b _hb
            exact ⟨(Fin.rev b.1, b.2), by simp⟩
          · intro p _hp
            simp
    _ = -∑ a : Fin (n * (d + 1)),
          (x a : ℂ) * (section43NegRevFlat d n ξL a : ℂ) := by
          rw [← Finset.sum_neg_distrib]
          rw [← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl ?_
          intro p _hp
          simp [section43NegRevFlat]

/-- Flattened Borchers conjugation is conjugation after flat chronological
reversal. -/
theorem flatten_borchersConj_eq_star_flatten_comp_flatReverse
    (d n : ℕ) [NeZero d]
    (φ : SchwartzNPoint d n)
    (x : Fin (n * (d + 1)) → ℝ) :
    flattenSchwartzNPoint (d := d) φ.borchersConj x =
      starRingEnd ℂ
        (flattenSchwartzNPoint (d := d) φ
          (section43FlatReverseCLE d n x)) := by
  simp only [flattenSchwartzNPoint_apply, SchwartzMap.borchersConj_apply]
  apply congrArg (starRingEnd ℂ)
  congr 1
  ext i μ
  simp [section43FlatReverseCLE_apply]

/-- Flat chronological reversal is involutive. -/
theorem section43FlatReverseCLE_involutive
    (d n : ℕ) [NeZero d]
    (x : Fin (n * (d + 1)) → ℝ) :
    section43FlatReverseCLE d n (section43FlatReverseCLE d n x) = x := by
  ext a
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
  rw [section43FlatReverseCLE_apply, section43FlatReverseCLE_apply,
    Fin.rev_rev]

/-- Physics Fourier transform of a Borchers-conjugated flattened component. -/
theorem physicsFourierFlatCLM_borchersConj_apply
    (d n : ℕ) [NeZero d]
    (φ : SchwartzNPoint d n)
    (ξL : Fin (n * (d + 1)) → ℝ) :
    physicsFourierFlatCLM
        (flattenSchwartzNPoint (d := d) φ.borchersConj) ξL =
      star
        (physicsFourierFlatCLM
          (flattenSchwartzNPoint (d := d) φ)
          (section43NegRevFlat d n ξL)) := by
  rw [← physicsFourierFlatCLM_integral, ← physicsFourierFlatCLM_integral]
  let R := section43FlatReverseCLE d n
  let η := section43NegRevFlat d n ξL
  have hcomp := (section43FlatReverseCLE_measurePreserving d n).integral_comp
    (R.toHomeomorph.measurableEmbedding)
    (fun x : Fin (n * (d + 1)) → ℝ =>
      Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξL i : ℂ)) *
        flattenSchwartzNPoint (d := d) φ.borchersConj x)
  calc
    (∫ x : Fin (n * (d + 1)) → ℝ,
      Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξL i : ℂ)) *
        flattenSchwartzNPoint (d := d) φ.borchersConj x)
        = ∫ x : Fin (n * (d + 1)) → ℝ,
            Complex.exp (Complex.I * ∑ i, ((R x) i : ℂ) * (ξL i : ℂ)) *
              flattenSchwartzNPoint (d := d) φ.borchersConj (R x) := by
            exact hcomp.symm
    _ = ∫ x : Fin (n * (d + 1)) → ℝ,
          starRingEnd ℂ
            (Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (η i : ℂ)) *
              flattenSchwartzNPoint (d := d) φ x) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [flatten_borchersConj_eq_star_flatten_comp_flatReverse]
          dsimp only [R, η]
          rw [section43FlatReverseCLE_involutive]
          rw [section43FlatReverse_pair_eq_neg_negRevFlat_pair]
          simp only [map_mul]
          congr 1
          have harg : Complex.I * -∑ a,
              (x a : ℂ) * (section43NegRevFlat d n ξL a : ℂ) =
              starRingEnd ℂ (Complex.I * ∑ a,
                (x a : ℂ) * (section43NegRevFlat d n ξL a : ℂ)) := by
            simp
          rw [harg, Complex.exp_conj]
    _ = starRingEnd ℂ (∫ x : Fin (n * (d + 1)) → ℝ,
          Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (η i : ℂ)) *
            flattenSchwartzNPoint (d := d) φ x) := by
          exact _root_.integral_conj

/-- Split a flat finite-dimensional coordinate block into its first and last
flat coordinate blocks. -/
def section43FlatProductSplitMeasurableEquiv (a b : ℕ) :
    (Fin (a + b) → ℝ) ≃ᵐ ((Fin a → ℝ) × (Fin b → ℝ)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))

theorem section43FlatProductSplitMeasurableEquiv_measurePreserving
    (a b : ℕ) :
    MeasureTheory.MeasurePreserving
      (section43FlatProductSplitMeasurableEquiv a b)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin (a + b) → ℝ))
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin a → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin b → ℝ))) := by
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
  have he1 : MeasureTheory.MeasurePreserving e1 MeasureTheory.volume MeasureTheory.volume := by
    simpa [e1] using
      (MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : Fin (a + b) => ℝ)
        (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)))
  have he2 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))
      MeasureTheory.volume
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin a → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin b → ℝ))) := by
    exact MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin a ⊕ Fin b => ℝ)
  exact he2.comp (he1.symm e1)

theorem section43FlatProductSplitMeasurableEquiv_fst_apply
    (a b : ℕ) (x : Fin (a + b) → ℝ) (i : Fin a) :
    (section43FlatProductSplitMeasurableEquiv a b x).1 i = x (Fin.castAdd b i) := by
  rw [section43FlatProductSplitMeasurableEquiv]
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi]
  change ((Equiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).symm x) (Sum.inl i) =
    x (Fin.castAdd b i)
  have h := Equiv.piCongrLeft_apply_apply
    (fun _ : Fin (a + b) => ℝ)
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
    ((Equiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).symm x)
    (Sum.inl i)
  rw [← h]
  simp [finSumFinEquiv_apply_left]

theorem section43FlatProductSplitMeasurableEquiv_snd_apply
    (a b : ℕ) (x : Fin (a + b) → ℝ) (j : Fin b) :
    (section43FlatProductSplitMeasurableEquiv a b x).2 j = x (Fin.natAdd a j) := by
  rw [section43FlatProductSplitMeasurableEquiv]
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi]
  change ((Equiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).symm x) (Sum.inr j) =
    x (Fin.natAdd a j)
  have h := Equiv.piCongrLeft_apply_apply
    (fun _ : Fin (a + b) => ℝ)
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
    ((Equiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).symm x)
    (Sum.inr j)
  rw [← h]
  simp [finSumFinEquiv_apply_right]

theorem section43FlatProductSplitMeasurableEquiv_fst_eq_splitFirst
    (a b : ℕ) (x : Fin (a + b) → ℝ) :
    (section43FlatProductSplitMeasurableEquiv a b x).1 = splitFirst a b x := by
  ext i
  exact section43FlatProductSplitMeasurableEquiv_fst_apply a b x i

theorem section43FlatProductSplitMeasurableEquiv_snd_eq_splitLast
    (a b : ℕ) (x : Fin (a + b) → ℝ) :
    (section43FlatProductSplitMeasurableEquiv a b x).2 = splitLast a b x := by
  ext i
  exact section43FlatProductSplitMeasurableEquiv_snd_apply a b x i

theorem splitFirst_castFinCLE_symm_eq_section43SplitLeftFlat
    (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    splitFirst (n * (d + 1)) (r * (d + 1))
        ((castFinCLE (by ring : n * (d + 1) + r * (d + 1) =
          (n + r) * (d + 1))).symm ξ) =
      section43SplitLeftFlat d n r ξ := by
  ext a
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
  rw [section43SplitLeftFlat_apply]
  simp only [splitFirst, castFinCLE_symm_apply]
  refine congrArg ξ ?_
  apply Fin.ext
  simp [finProdFinEquiv]

theorem splitLast_castFinCLE_symm_eq_section43SplitRightFlat
    (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    splitLast (n * (d + 1)) (r * (d + 1))
        ((castFinCLE (by ring : n * (d + 1) + r * (d + 1) =
          (n + r) * (d + 1))).symm ξ) =
      section43SplitRightFlat d n r ξ := by
  ext a
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
  rw [section43SplitRightFlat_apply]
  simp only [splitLast, castFinCLE_symm_apply]
  refine congrArg ξ ?_
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

theorem section43_fullFlat_pair_eq_splitFlat_pair
    (d n r : ℕ) [NeZero d]
    (x ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    (∑ a : Fin ((n + r) * (d + 1)), (x a : ℂ) * (ξ a : ℂ)) =
      (∑ a : Fin (n * (d + 1)),
        (section43SplitLeftFlat d n r x a : ℂ) *
          (section43SplitLeftFlat d n r ξ a : ℂ)) +
      (∑ a : Fin (r * (d + 1)),
        (section43SplitRightFlat d n r x a : ℂ) *
          (section43SplitRightFlat d n r ξ a : ℂ)) := by
  classical
  let h : n * (d + 1) + r * (d + 1) = (n + r) * (d + 1) := by ring
  calc
    (∑ a : Fin ((n + r) * (d + 1)), (x a : ℂ) * (ξ a : ℂ))
        = ∑ a : Fin (n * (d + 1) + r * (d + 1)),
            (x ((finCongr h) a) : ℂ) * (ξ ((finCongr h) a) : ℂ) := by
          rw [← (finCongr h).sum_comp]
    _ = (∑ a : Fin (n * (d + 1)),
          (x ((finCongr h) (Fin.castAdd (r * (d + 1)) a)) : ℂ) *
            (ξ ((finCongr h) (Fin.castAdd (r * (d + 1)) a)) : ℂ)) +
        (∑ a : Fin (r * (d + 1)),
          (x ((finCongr h) (Fin.natAdd (n * (d + 1)) a)) : ℂ) *
            (ξ ((finCongr h) (Fin.natAdd (n * (d + 1)) a)) : ℂ)) := by
          rw [Fin.sum_univ_add]
    _ = (∑ a : Fin (n * (d + 1)),
        (section43SplitLeftFlat d n r x a : ℂ) *
          (section43SplitLeftFlat d n r ξ a : ℂ)) +
      (∑ a : Fin (r * (d + 1)),
        (section43SplitRightFlat d n r x a : ℂ) *
          (section43SplitRightFlat d n r ξ a : ℂ)) := by
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro a _ha
            obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
            rw [section43SplitLeftFlat_apply, section43SplitLeftFlat_apply]
            have hidx : (finCongr h) (Fin.castAdd (r * (d + 1)) (finProdFinEquiv p)) =
                finProdFinEquiv (Fin.castAdd r p.1, p.2) := by
              apply Fin.ext
              simp [finProdFinEquiv]
            rw [hidx]
          · refine Finset.sum_congr rfl ?_
            intro a _ha
            obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
            rw [section43SplitRightFlat_apply, section43SplitRightFlat_apply]
            have hidx : (finCongr h) (Fin.natAdd (n * (d + 1)) (finProdFinEquiv p)) =
                finProdFinEquiv (Fin.natAdd n p.1, p.2) := by
              apply Fin.ext
              simp [finProdFinEquiv]
              ring
            rw [hidx]

def section43FullFlatProductSplitMeasurableEquiv
    (d n r : ℕ) [NeZero d] :
    (Fin ((n + r) * (d + 1)) → ℝ) ≃ᵐ
      ((Fin (n * (d + 1)) → ℝ) × (Fin (r * (d + 1)) → ℝ)) :=
  ((MeasurableEquiv.piCongrLeft
    (fun _ : Fin ((n + r) * (d + 1)) => ℝ)
    (finCongr (by ring : n * (d + 1) + r * (d + 1) =
      (n + r) * (d + 1)))).symm).trans
    (section43FlatProductSplitMeasurableEquiv
      (n * (d + 1)) (r * (d + 1)))

theorem section43FullFlatProductSplitMeasurableEquiv_measurePreserving
    (d n r : ℕ) [NeZero d] :
    MeasureTheory.MeasurePreserving
      (section43FullFlatProductSplitMeasurableEquiv d n r)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin ((n + r) * (d + 1)) → ℝ))
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin (n * (d + 1)) → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin (r * (d + 1)) → ℝ))) := by
  let h : n * (d + 1) + r * (d + 1) = (n + r) * (d + 1) := by ring
  let e1 := MeasurableEquiv.piCongrLeft
    (fun _ : Fin ((n + r) * (d + 1)) => ℝ) (finCongr h)
  have he1 : MeasureTheory.MeasurePreserving e1 MeasureTheory.volume MeasureTheory.volume := by
    simpa [e1] using
      (MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : Fin ((n + r) * (d + 1)) => ℝ) (finCongr h))
  have he2 := section43FlatProductSplitMeasurableEquiv_measurePreserving
    (n * (d + 1)) (r * (d + 1))
  exact he2.comp (he1.symm e1)

theorem section43FullFlatProductSplitMeasurableEquiv_fst_apply
    (d n r : ℕ) [NeZero d]
    (x : Fin ((n + r) * (d + 1)) → ℝ) :
    (section43FullFlatProductSplitMeasurableEquiv d n r x).1 =
      section43SplitLeftFlat d n r x := by
  change (section43FlatProductSplitMeasurableEquiv (n * (d + 1)) (r * (d + 1))
      ((castFinCLE (by ring : n * (d + 1) + r * (d + 1) =
          (n + r) * (d + 1))).symm x)).1 =
      section43SplitLeftFlat d n r x
  rw [section43FlatProductSplitMeasurableEquiv_fst_eq_splitFirst]
  exact splitFirst_castFinCLE_symm_eq_section43SplitLeftFlat d n r x

theorem section43FullFlatProductSplitMeasurableEquiv_snd_apply
    (d n r : ℕ) [NeZero d]
    (x : Fin ((n + r) * (d + 1)) → ℝ) :
    (section43FullFlatProductSplitMeasurableEquiv d n r x).2 =
      section43SplitRightFlat d n r x := by
  change (section43FlatProductSplitMeasurableEquiv (n * (d + 1)) (r * (d + 1))
      ((castFinCLE (by ring : n * (d + 1) + r * (d + 1) =
          (n + r) * (d + 1))).symm x)).2 =
      section43SplitRightFlat d n r x
  rw [section43FlatProductSplitMeasurableEquiv_snd_eq_splitLast]
  exact splitLast_castFinCLE_symm_eq_section43SplitRightFlat d n r x

/-- The physics Fourier transform factors over a reindexed tensor product. -/
theorem physicsFourierFlatCLM_reindex_tensorProduct_apply
    (d n r : ℕ) [NeZero d]
    (F : SchwartzMap (Fin (n * (d + 1)) → ℝ) ℂ)
    (G : SchwartzMap (Fin (r * (d + 1)) → ℝ) ℂ)
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    physicsFourierFlatCLM
      (reindexSchwartzFin
        (by ring : n * (d + 1) + r * (d + 1) = (n + r) * (d + 1))
        (F.tensorProduct G)) ξ =
    physicsFourierFlatCLM F (section43SplitLeftFlat d n r ξ) *
      physicsFourierFlatCLM G (section43SplitRightFlat d n r ξ) := by
  rw [← physicsFourierFlatCLM_integral, ← physicsFourierFlatCLM_integral,
    ← physicsFourierFlatCLM_integral]
  let e := section43FullFlatProductSplitMeasurableEquiv d n r
  let ξL := section43SplitLeftFlat d n r ξ
  let ξR := section43SplitRightFlat d n r ξ
  let g : ((Fin (n * (d + 1)) → ℝ) × (Fin (r * (d + 1)) → ℝ)) → ℂ := fun p =>
    Complex.exp (Complex.I *
      ((∑ a, (p.1 a : ℂ) * (ξL a : ℂ)) +
       (∑ b, (p.2 b : ℂ) * (ξR b : ℂ)))) * (F p.1 * G p.2)
  have he := section43FullFlatProductSplitMeasurableEquiv_measurePreserving d n r
  calc
    (∫ x : Fin ((n + r) * (d + 1)) → ℝ,
      Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) *
        reindexSchwartzFin
          (by ring : n * (d + 1) + r * (d + 1) = (n + r) * (d + 1))
          (F.tensorProduct G) x)
        = ∫ x : Fin ((n + r) * (d + 1)) → ℝ, g (e x) := by
          apply integral_congr_ae
          filter_upwards with x
          dsimp [g]
          rw [section43FullFlatProductSplitMeasurableEquiv_fst_apply]
          rw [section43FullFlatProductSplitMeasurableEquiv_snd_apply]
          rw [splitFirst_castFinCLE_symm_eq_section43SplitLeftFlat]
          rw [splitLast_castFinCLE_symm_eq_section43SplitRightFlat]
          rw [section43_fullFlat_pair_eq_splitFlat_pair]
    _ = ∫ p : (Fin (n * (d + 1)) → ℝ) × (Fin (r * (d + 1)) → ℝ), g p := by
          exact he.integral_comp' (g := g)
    _ = ∫ p : (Fin (n * (d + 1)) → ℝ) × (Fin (r * (d + 1)) → ℝ),
          (Complex.exp (Complex.I * ∑ a, (p.1 a : ℂ) * (ξL a : ℂ)) * F p.1) *
            (Complex.exp (Complex.I * ∑ b, (p.2 b : ℂ) * (ξR b : ℂ)) * G p.2) := by
          apply integral_congr_ae
          filter_upwards with p
          dsimp [g]
          rw [mul_add, Complex.exp_add]
          ring
    _ = (∫ x : Fin (n * (d + 1)) → ℝ,
          Complex.exp (Complex.I * ∑ a, (x a : ℂ) * (ξL a : ℂ)) * F x) *
        (∫ y : Fin (r * (d + 1)) → ℝ,
          Complex.exp (Complex.I * ∑ b, (y b : ℂ) * (ξR b : ℂ)) * G y) := by
          convert MeasureTheory.integral_prod_mul
            (μ := (MeasureTheory.volume :
              MeasureTheory.Measure (Fin (n * (d + 1)) → ℝ)))
            (ν := (MeasureTheory.volume :
              MeasureTheory.Measure (Fin (r * (d + 1)) → ℝ)))
            (f := fun x : Fin (n * (d + 1)) → ℝ =>
              Complex.exp (Complex.I * ∑ a, (x a : ℂ) * (ξL a : ℂ)) * F x)
            (g := fun y : Fin (r * (d + 1)) → ℝ =>
              Complex.exp (Complex.I * ∑ b, (y b : ℂ) * (ξR b : ℂ)) * G y) using 1 <;> rfl

@[simp] theorem section43LeftBorchersBlock_apply
    (d n r : ℕ) [NeZero d] (hr : 0 < r)
    (q : NPointDomain d (n + r))
    (i : Fin n) (μ : Fin (d + 1)) :
    section43LeftBorchersBlock d n r hr q i μ =
      q ⟨n - i.val, by omega⟩ μ := rfl

/-- The shifted Borchers-left block as a continuous linear map. -/
noncomputable def section43LeftBorchersBlockCLM
    (d n r : ℕ) [NeZero d] (hr : 0 < r) :
    NPointDomain d (n + r) →L[ℝ] NPointDomain d n where
  toFun := section43LeftBorchersBlock d n r hr
  map_add' := by
    intro q q'
    ext i μ
    simp [section43LeftBorchersBlock, Pi.add_apply]
  map_smul' := by
    intro c q
    ext i μ
    simp [section43LeftBorchersBlock, Pi.smul_apply]
  cont := by
    unfold section43LeftBorchersBlock
    fun_prop

@[simp] theorem section43LeftBorchersBlockCLM_apply
    (d n r : ℕ) [NeZero d] (hr : 0 < r)
    (q : NPointDomain d (n + r)) :
    section43LeftBorchersBlockCLM d n r hr q =
      section43LeftBorchersBlock d n r hr q := rfl

/-- The ordinary right-tail block as a continuous linear map. -/
noncomputable def section43RightTailBlockCLM
    (d n r : ℕ) [NeZero d] :
    NPointDomain d (n + r) →L[ℝ] NPointDomain d r where
  toFun := section43RightTailBlock d n r
  map_add' := by
    intro q q'
    ext i μ
    simp [section43RightTailBlock, Pi.add_apply]
  map_smul' := by
    intro c q
    ext i μ
    simp [section43RightTailBlock, Pi.smul_apply]
  cont := by
    unfold section43RightTailBlock
    fun_prop

@[simp] theorem section43RightTailBlockCLM_apply
    (d n r : ℕ) [NeZero d]
    (q : NPointDomain d (n + r)) :
    section43RightTailBlockCLM d n r q =
      section43RightTailBlock d n r q := rfl

/-- The shifted Borchers-left block pulled back to full flat frequency
coordinates through cumulative-tail momentum. -/
noncomputable def section43LeftBorchersFlatCLM
    (d n r : ℕ) [NeZero d] (hr : 0 < r) :
    (Fin ((n + r) * (d + 1)) → ℝ) →L[ℝ] NPointDomain d n :=
  (section43LeftBorchersBlockCLM d n r hr).comp
    (section43CumulativeTailMomentumCLE d (n + r)).toContinuousLinearMap

@[simp] theorem section43LeftBorchersFlatCLM_apply
    (d n r : ℕ) [NeZero d] (hr : 0 < r)
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    section43LeftBorchersFlatCLM d n r hr ξ =
      section43LeftBorchersBlock d n r hr
        (section43CumulativeTailMomentumCLE d (n + r) ξ) := rfl

/-- The ordinary right-tail block pulled back to full flat frequency
coordinates through cumulative-tail momentum. -/
noncomputable def section43RightTailFlatCLM
    (d n r : ℕ) [NeZero d] :
    (Fin ((n + r) * (d + 1)) → ℝ) →L[ℝ] NPointDomain d r :=
  (section43RightTailBlockCLM d n r).comp
    (section43CumulativeTailMomentumCLE d (n + r)).toContinuousLinearMap

@[simp] theorem section43RightTailFlatCLM_apply
    (d n r : ℕ) [NeZero d]
    (ξ : Fin ((n + r) * (d + 1)) → ℝ) :
    section43RightTailFlatCLM d n r ξ =
      section43RightTailBlock d n r
        (section43CumulativeTailMomentumCLE d (n + r) ξ) := rfl

/-- Pointwise product of scalar-valued Schwartz maps. -/
def section43SchwartzMul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) F G

@[simp] theorem section43SchwartzMul_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : SchwartzMap E ℂ) (x : E) :
    section43SchwartzMul F G x = F x * G x := rfl

/-- Split cumulative-tail coordinates into the zeroth momentum coordinate and
the remaining tail coordinates. -/
noncomputable def section43CumulativeTailHeadTailLinearEquiv
    (d N' : ℕ) [NeZero d] :
    NPointDomain d (N' + 1) ≃ₗ[ℝ]
      (SpacetimeDim d × NPointDomain d N') where
  toFun q := (q 0, fun j => q j.succ)
  invFun p := fun i => Fin.cases p.1 p.2 i
  map_add' := by
    intro q r
    ext i μ <;> rfl
  map_smul' := by
    intro a q
    ext i μ <;> rfl
  left_inv := by
    intro q
    ext i μ
    cases i using Fin.cases <;> rfl
  right_inv := by
    intro p
    ext i μ <;> rfl

/-- Continuous-linear cumulative-tail head-tail split. -/
noncomputable def section43CumulativeTailHeadTailCLE
    (d N' : ℕ) [NeZero d] :
    NPointDomain d (N' + 1) ≃L[ℝ]
      (SpacetimeDim d × NPointDomain d N') :=
  (section43CumulativeTailHeadTailLinearEquiv d N').toContinuousLinearEquiv

@[simp] theorem section43CumulativeTailHeadTailCLE_head
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) :
    (section43CumulativeTailHeadTailCLE d N' q).1 = q 0 := rfl

@[simp] theorem section43CumulativeTailHeadTailCLE_tail
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) (j : Fin N') :
    (section43CumulativeTailHeadTailCLE d N' q).2 j = q j.succ := rfl

@[simp] theorem section43CumulativeTailHeadTailCLE_symm_zero
    (d N' : ℕ) [NeZero d]
    (p : SpacetimeDim d × NPointDomain d N') :
    (section43CumulativeTailHeadTailCLE d N').symm p 0 = p.1 := rfl

@[simp] theorem section43CumulativeTailHeadTailCLE_symm_succ
    (d N' : ℕ) [NeZero d]
    (p : SpacetimeDim d × NPointDomain d N') (j : Fin N') :
    (section43CumulativeTailHeadTailCLE d N').symm p j.succ = p.2 j := rfl

/-- Forward flattened head-tail coordinates for cumulative-tail momenta. -/
def section43CumulativeTailHeadTailFlatForward
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) :
    Fin ((d + 1) + (N' * (d + 1))) → ℝ :=
  Fin.addCases
    (fun μ : Fin (d + 1) => q 0 μ)
    (fun j : Fin (N' * (d + 1)) =>
      let p := finProdFinEquiv.symm j
      q p.1.succ p.2)

/-- Inverse to `section43CumulativeTailHeadTailFlatForward`. -/
def section43CumulativeTailHeadTailFlatInverse
    (d N' : ℕ) [NeZero d]
    (η : Fin ((d + 1) + (N' * (d + 1))) → ℝ) :
    NPointDomain d (N' + 1) :=
  fun i μ =>
    Fin.cases
      (η (Fin.castAdd (N' * (d + 1)) μ))
      (fun j : Fin N' => η (Fin.natAdd (d + 1) (finProdFinEquiv (j, μ))))
      i

@[simp] theorem section43CumulativeTailHeadTailFlatForward_head
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) (μ : Fin (d + 1)) :
    section43CumulativeTailHeadTailFlatForward d N' q
        (Fin.castAdd (N' * (d + 1)) μ) =
      q 0 μ := by
  simp [section43CumulativeTailHeadTailFlatForward]

@[simp] theorem section43CumulativeTailHeadTailFlatForward_tail
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) (j : Fin N') (μ : Fin (d + 1)) :
    section43CumulativeTailHeadTailFlatForward d N' q
        (Fin.natAdd (d + 1) (finProdFinEquiv (j, μ))) =
      q j.succ μ := by
  unfold section43CumulativeTailHeadTailFlatForward
  rw [Fin.addCases_right]
  change
    q (finProdFinEquiv.symm (finProdFinEquiv (j, μ))).1.succ
        (finProdFinEquiv.symm (finProdFinEquiv (j, μ))).2 =
      q j.succ μ
  simp

@[simp] theorem section43CumulativeTailHeadTailFlatInverse_zero
    (d N' : ℕ) [NeZero d]
    (η : Fin ((d + 1) + (N' * (d + 1))) → ℝ) (μ : Fin (d + 1)) :
    section43CumulativeTailHeadTailFlatInverse d N' η 0 μ =
      η (Fin.castAdd (N' * (d + 1)) μ) := by
  simp [section43CumulativeTailHeadTailFlatInverse]

@[simp] theorem section43CumulativeTailHeadTailFlatInverse_succ
    (d N' : ℕ) [NeZero d]
    (η : Fin ((d + 1) + (N' * (d + 1))) → ℝ)
    (j : Fin N') (μ : Fin (d + 1)) :
    section43CumulativeTailHeadTailFlatInverse d N' η j.succ μ =
      η (Fin.natAdd (d + 1) (finProdFinEquiv (j, μ))) := by
  simp [section43CumulativeTailHeadTailFlatInverse]

noncomputable def section43CumulativeTailHeadTailFlatLinearEquiv
    (d N' : ℕ) [NeZero d] :
    NPointDomain d (N' + 1) ≃ₗ[ℝ]
      (Fin ((d + 1) + (N' * (d + 1))) → ℝ) where
  toFun := section43CumulativeTailHeadTailFlatForward d N'
  invFun := section43CumulativeTailHeadTailFlatInverse d N'
  map_add' := by
    intro q r
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro μ
      simp [section43CumulativeTailHeadTailFlatForward, Pi.add_apply]
    · intro j
      obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective j
      rcases p with ⟨j, μ⟩
      simp [section43CumulativeTailHeadTailFlatForward, Pi.add_apply]
  map_smul' := by
    intro a q
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro μ
      simp [section43CumulativeTailHeadTailFlatForward, Pi.smul_apply]
    · intro j
      obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective j
      rcases p with ⟨j, μ⟩
      simp [section43CumulativeTailHeadTailFlatForward, Pi.smul_apply]
  left_inv := by
    intro q
    ext i μ
    cases i using Fin.cases <;> simp
  right_inv := by
    intro η
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro μ
      simp
    · intro j
      obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective j
      rcases p with ⟨j, μ⟩
      simp

/-- Flattened head-tail coordinates for cumulative-tail momenta: the head is
`q 0`, followed by the flattened tail `(q 1, ..., q N')`. -/
noncomputable def section43CumulativeTailHeadTailFlatCLE
    (d N' : ℕ) [NeZero d] :
    NPointDomain d (N' + 1) ≃L[ℝ]
      (Fin ((d + 1) + (N' * (d + 1))) → ℝ) :=
  (section43CumulativeTailHeadTailFlatLinearEquiv d N').toContinuousLinearEquiv

@[simp] theorem section43CumulativeTailHeadTailFlatCLE_splitFirst
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) :
    splitFirst (d + 1) (N' * (d + 1))
        (section43CumulativeTailHeadTailFlatCLE d N' q) =
      q 0 := by
  ext μ
  simp [splitFirst, section43CumulativeTailHeadTailFlatCLE,
    section43CumulativeTailHeadTailFlatLinearEquiv]

@[simp] theorem section43CumulativeTailHeadTailFlatCLE_splitLast
    (d N' : ℕ) [NeZero d]
    (q : NPointDomain d (N' + 1)) :
    splitLast (d + 1) (N' * (d + 1))
        (section43CumulativeTailHeadTailFlatCLE d N' q) =
      flattenCLEquivReal N' (d + 1) (fun j : Fin N' => q j.succ) := by
  ext j
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective j
  rcases p with ⟨j, μ⟩
  simp [splitLast, section43CumulativeTailHeadTailFlatCLE,
    section43CumulativeTailHeadTailFlatLinearEquiv,
    flattenCLEquivReal_apply]

/-- For `0 < n`, tail coordinates determine the Borchers-left block together
with the right tail block.  The source represents `(q 1, ..., q (n + m))`;
the output duplicates the shared coordinate `q n` but forgets no tail
coordinate. -/
noncomputable def section43TailToBorchersProductCLM
    (d n m : ℕ) [NeZero d] (hn : 0 < n) :
    NPointDomain d (n + m) →L[ℝ]
      (NPointDomain d n × NPointDomain d (m + 1)) where
  toFun qt :=
    (fun i μ => qt ⟨n - 1 - i.val, by omega⟩ μ,
     fun j μ => qt ⟨n - 1 + j.val, by omega⟩ μ)
  map_add' := by
    intro q r
    ext i μ <;> rfl
  map_smul' := by
    intro a q
    ext i μ <;> rfl
  cont := by
    fun_prop

@[simp] theorem section43TailToBorchersProductCLM_left_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) (i : Fin n) (μ : Fin (d + 1)) :
    (section43TailToBorchersProductCLM d n m hn qt).1 i μ =
      qt ⟨n - 1 - i.val, by omega⟩ μ := rfl

@[simp] theorem section43TailToBorchersProductCLM_right_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) (j : Fin (m + 1)) (μ : Fin (d + 1)) :
    (section43TailToBorchersProductCLM d n m hn qt).2 j μ =
      qt ⟨n - 1 + j.val, by omega⟩ μ := rfl

/-- The tail-to-Borchers product map is injective: the left output recovers
tail coordinates before `q n`, and the right output recovers coordinates from
`q n` onward. -/
theorem section43TailToBorchersProductCLM_injective
    (d n m : ℕ) [NeZero d] (hn : 0 < n) :
    Function.Injective (section43TailToBorchersProductCLM d n m hn) := by
  intro q r hqr
  ext k μ
  by_cases hk : k.val < n
  · let i : Fin n := ⟨n - 1 - k.val, by omega⟩
    have hleft :=
      congrArg
        (fun p : NPointDomain d n × NPointDomain d (m + 1) => p.1 i μ) hqr
    have hidx : (⟨n - 1 - i.val, by omega⟩ : Fin (n + m)) = k := by
      apply Fin.ext
      dsimp [i]
      omega
    simpa [i, hidx] using hleft
  · let j : Fin (m + 1) := ⟨k.val - (n - 1), by omega⟩
    have hright :=
      congrArg
        (fun p : NPointDomain d n × NPointDomain d (m + 1) => p.2 j μ) hqr
    have hidx : (⟨n - 1 + j.val, by omega⟩ : Fin (n + m)) = k := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa [j, hidx] using hright

/-- Raw coordinate function underlying the direct concat tail map. -/
def section43TailToBorchersConcatFun
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) : NPointDomain d (n + (m + 1)) :=
    Fin.addCases
      (fun i : Fin n => qt ⟨n - 1 - i.val, by omega⟩)
      (fun j : Fin (m + 1) => qt ⟨n - 1 + j.val, by omega⟩)

/-- Direct concat version of the injective tail map.  This is the shape needed
to pull back `SchwartzMap.tensorProduct`: the first `n` coordinates are the
Borchers-left block, and the final `m + 1` coordinates are the right tail. -/
noncomputable def section43TailToBorchersConcatCLM
    (d n m : ℕ) [NeZero d] (hn : 0 < n) :
    NPointDomain d (n + m) →L[ℝ] NPointDomain d (n + (m + 1)) where
  toFun := section43TailToBorchersConcatFun d n m hn
  map_add' := by
    intro q r
    ext k μ
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [section43TailToBorchersConcatFun, Pi.add_apply]
    · intro j
      simp [section43TailToBorchersConcatFun, Pi.add_apply]
  map_smul' := by
    intro a q
    ext k μ
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [section43TailToBorchersConcatFun, Pi.smul_apply]
    · intro j
      simp [section43TailToBorchersConcatFun, Pi.smul_apply]
  cont := by
    apply continuous_pi
    intro k
    apply continuous_pi
    intro μ
    refine Fin.addCases ?_ ?_ k
    · intro i
      let idx : Fin (n + m) := ⟨n - 1 - i.val, by omega⟩
      rw [show
        (fun a => section43TailToBorchersConcatFun d n m hn a
          (Fin.castAdd (m + 1) i) μ) = (fun qt => qt idx μ) by
          funext qt
          simp [section43TailToBorchersConcatFun, idx]]
      exact (continuous_apply μ).comp (continuous_apply idx)
    · intro j
      let idx : Fin (n + m) := ⟨n - 1 + j.val, by omega⟩
      rw [show
        (fun a => section43TailToBorchersConcatFun d n m hn a
          (Fin.natAdd n j) μ) = (fun qt => qt idx μ) by
          funext qt
          simp [section43TailToBorchersConcatFun, idx]]
      exact (continuous_apply μ).comp (continuous_apply idx)

@[simp] theorem section43TailToBorchersConcatCLM_left_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) (i : Fin n) (μ : Fin (d + 1)) :
    section43TailToBorchersConcatCLM d n m hn qt (Fin.castAdd (m + 1) i) μ =
      qt ⟨n - 1 - i.val, by omega⟩ μ := by
  change section43TailToBorchersConcatFun d n m hn qt
      (Fin.castAdd (m + 1) i) μ = qt ⟨n - 1 - i.val, by omega⟩ μ
  simp [section43TailToBorchersConcatFun]

@[simp] theorem section43TailToBorchersConcatCLM_right_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) (j : Fin (m + 1)) (μ : Fin (d + 1)) :
    section43TailToBorchersConcatCLM d n m hn qt (Fin.natAdd n j) μ =
      qt ⟨n - 1 + j.val, by omega⟩ μ := by
  change section43TailToBorchersConcatFun d n m hn qt
      (Fin.natAdd n j) μ = qt ⟨n - 1 + j.val, by omega⟩ μ
  simp [section43TailToBorchersConcatFun]

@[simp] theorem section43TailToBorchersConcatCLM_splitFirst
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) :
    splitFirst n (m + 1) (section43TailToBorchersConcatCLM d n m hn qt) =
      (section43TailToBorchersProductCLM d n m hn qt).1 := by
  ext i μ
  simp [splitFirst]

@[simp] theorem section43TailToBorchersConcatCLM_splitLast
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (qt : NPointDomain d (n + m)) :
    splitLast n (m + 1) (section43TailToBorchersConcatCLM d n m hn qt) =
      (section43TailToBorchersProductCLM d n m hn qt).2 := by
  ext j μ
  simp [splitLast]

/-- The direct concat tail map is injective, because its split outputs recover
the already-injective product tail map. -/
theorem section43TailToBorchersConcatCLM_injective
    (d n m : ℕ) [NeZero d] (hn : 0 < n) :
    Function.Injective (section43TailToBorchersConcatCLM d n m hn) := by
  intro q r hqr
  apply section43TailToBorchersProductCLM_injective d n m hn
  apply Prod.ext
  · rw [← section43TailToBorchersConcatCLM_splitFirst d n m hn q,
      ← section43TailToBorchersConcatCLM_splitFirst d n m hn r, hqr]
  · rw [← section43TailToBorchersConcatCLM_splitLast d n m hn q,
      ← section43TailToBorchersConcatCLM_splitLast d n m hn r, hqr]

/-- Finite-dimensional injectivity gives the antilipschitz condition for the
direct concat pullback. -/
theorem section43TailToBorchersConcatCLM_antilipschitz
    (d n m : ℕ) [NeZero d] (hn : 0 < n) :
    ∃ K, AntilipschitzWith K (section43TailToBorchersConcatCLM d n m hn) := by
  rcases (((section43TailToBorchersConcatCLM d n m hn :
      NPointDomain d (n + m) →L[ℝ] NPointDomain d (n + (m + 1))) :
      NPointDomain d (n + m) →ₗ[ℝ] NPointDomain d (n + (m + 1))).injective_iff_antilipschitz.mp
        (section43TailToBorchersConcatCLM_injective d n m hn)) with
    ⟨K, _hKpos, hK⟩
  exact ⟨K, hK⟩

/-- The visible tail product in cumulative-tail coordinates, after removing
the total-momentum head coordinate.  This is a genuine Schwartz map because
the tail-to-concat map is injective/antilipschitz. -/
noncomputable def section43VisibleTailProductSchwartz
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (NPointDomain d (n + m)) ℂ :=
  let hanti := Classical.choose_spec
    (section43TailToBorchersConcatCLM_antilipschitz d n m hn)
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (section43TailToBorchersConcatCLM d n m hn).hasTemperateGrowth hanti
    (((section43FrequencyRepresentative (d := d) n φ).conj).tensorProduct
      (section43FrequencyRepresentative (d := d) (m + 1) ψ))

@[simp] theorem section43VisibleTailProductSchwartz_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1))
    (qt : NPointDomain d (n + m)) :
    section43VisibleTailProductSchwartz d n m hn φ ψ qt =
      star
        ((section43FrequencyRepresentative (d := d) n φ)
          (section43TailToBorchersProductCLM d n m hn qt).1) *
        (section43FrequencyRepresentative (d := d) (m + 1) ψ)
          (section43TailToBorchersProductCLM d n m hn qt).2 := by
  simp [section43VisibleTailProductSchwartz, SchwartzMap.tensorProduct_apply]

/-- Flatten the visible tail product so it can be extended by the head-block
bump construction. -/
noncomputable def section43VisibleTailProductFlatSchwartz
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (Fin ((n + m) * (d + 1)) → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (flattenCLEquivReal (n + m) (d + 1)).symm
    (section43VisibleTailProductSchwartz d n m hn φ ψ)

@[simp] theorem section43VisibleTailProductFlatSchwartz_apply
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1))
    (u : Fin ((n + m) * (d + 1)) → ℝ) :
    section43VisibleTailProductFlatSchwartz d n m hn φ ψ u =
      section43VisibleTailProductSchwartz d n m hn φ ψ
        ((flattenCLEquivReal (n + m) (d + 1)).symm u) := by
  simp [section43VisibleTailProductFlatSchwartz,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Head-bump extension of the visible tail product in flattened head-tail
coordinates.  This is the legal Schwartz replacement for the false pullback
of a tail function by a projection. -/
noncomputable def section43CutoffTailProductHeadTailSchwartz
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (Fin ((d + 1) + ((n + m) * (d + 1))) → ℝ) ℂ :=
  headBlockBumpExtension (d + 1) ((n + m) * (d + 1))
    (section43VisibleTailProductFlatSchwartz d n m hn φ ψ)

/-- Cutoff-tail product as a Schwartz function of the full cumulative-tail
coordinate `q`.  The cutoff is hidden in `headBlockBumpExtension`; on
`q 0 = 0` it evaluates to the visible tail product. -/
noncomputable def section43TotalMomentumCutoffSchwartz
    (d n m : ℕ) [NeZero d] (hn : 0 < n)
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (NPointDomain d (n + (m + 1))) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (section43CumulativeTailHeadTailFlatCLE d (n + m))
    (section43CutoffTailProductHeadTailSchwartz d n m hn φ ψ)

/-- The `n = 0` visible product branch.  No tail-only injective map is used:
the left factor is the vacuum/empty-block scalar and the right factor is the
full right frequency representative. -/
noncomputable def section43VisibleProductZeroLeftSchwartz
    (d m : ℕ) [NeZero d]
    (φ : SchwartzNPoint d 0) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (NPointDomain d (m + 1)) ℂ :=
  (star
    ((section43FrequencyRepresentative (d := d) 0 φ)
      (0 : NPointDomain d 0))) •
    (section43FrequencyRepresentative (d := d) (m + 1) ψ)

@[simp] theorem section43VisibleProductZeroLeftSchwartz_apply
    (d m : ℕ) [NeZero d]
    (φ : SchwartzNPoint d 0) (ψ : SchwartzNPoint d (m + 1))
    (q : NPointDomain d (m + 1)) :
    section43VisibleProductZeroLeftSchwartz d m φ ψ q =
      star
        ((section43FrequencyRepresentative (d := d) 0 φ)
          (0 : NPointDomain d 0)) *
        (section43FrequencyRepresentative (d := d) (m + 1) ψ) q := by
  simp [section43VisibleProductZeroLeftSchwartz, smul_eq_mul]

/-- The one-variable Paley test at positive imaginary height `t`, with the
`2π` scaling used by the Section 4.3 Fourier normalization. -/
noncomputable def section43PsiZTimeTest (t : ℝ) (ht : 0 < t) :
    SchwartzMap ℝ ℂ :=
  SCV.schwartzPsiZ
    (((2 * Real.pi : ℂ) * (t * Complex.I)))
    (by
      simpa [Complex.mul_im, ht.ne'] using
        mul_pos Real.two_pi_pos ht)

@[simp] theorem section43PsiZTimeTest_apply
    (t : ℝ) (ht : 0 < t) (η : ℝ) :
    section43PsiZTimeTest t ht η =
      SCV.psiZ (((2 * Real.pi : ℂ) * (t * Complex.I))) η := by
  simp [section43PsiZTimeTest, SCV.schwartzPsiZ_apply]

/-- The flat positive-time shift direction used locally in the Section 4.3
right block.  It matches the semigroup convention: shifting forward in
Euclidean time translates flat functions by `-e_time`. -/
abbrev section43FlatTimeShiftDirection (d n : ℕ) :
    Fin (n * (d + 1)) → ℝ :=
  fun k => if (finProdFinEquiv.symm k).2 = 0 then (-1 : ℝ) else 0

/-- The flat right-time-shift direction embedded in the full
`(n + (m + 1))` frequency coordinate. -/
noncomputable def section43SuccRightTimeShiftFlatDirection
    (d n m : ℕ) [NeZero d] :
    Fin ((n + (m + 1)) * (d + 1)) → ℝ :=
  castFinCLE (Nat.add_mul n (m + 1) (d + 1)).symm
    (zeroHeadBlockShift
      (m := n * (d + 1)) (n := (m + 1) * (d + 1))
      (section43FlatTimeShiftDirection d (m + 1)))

/-- Pairing with the embedded right-time-shift direction. -/
noncomputable def section43SuccRightTimeShiftPairingCLM
    (d n m : ℕ) [NeZero d] :
    (Fin ((n + (m + 1)) * (d + 1)) → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin ((n + (m + 1)) * (d + 1)),
    (section43SuccRightTimeShiftFlatDirection d n m i) •
      ContinuousLinearMap.proj (R := ℝ)
        (ι := Fin ((n + (m + 1)) * (d + 1))) (φ := fun _ => ℝ) i

@[simp] theorem section43SuccRightTimeShiftPairingCLM_apply
    (d n m : ℕ) [NeZero d]
    (ξ : Fin ((n + (m + 1)) * (d + 1)) → ℝ) :
    section43SuccRightTimeShiftPairingCLM d n m ξ =
      ∑ i : Fin ((n + (m + 1)) * (d + 1)),
        section43SuccRightTimeShiftFlatDirection d n m i * ξ i := by
  simp [section43SuccRightTimeShiftPairingCLM]

/-- The nonnegative Paley frequency on the spectral cone is
`η = -λ / (2π)`, where `λ` is the right-time-shift pairing. -/
noncomputable def section43SuccRightEtaCLM
    (d n m : ℕ) [NeZero d] :
    (Fin ((n + (m + 1)) * (d + 1)) → ℝ) →L[ℝ] ℝ :=
  (-(1 / (2 * Real.pi))) •
    section43SuccRightTimeShiftPairingCLM d n m

@[simp] theorem section43SuccRightEtaCLM_apply
    (d n m : ℕ) [NeZero d]
    (ξ : Fin ((n + (m + 1)) * (d + 1)) → ℝ) :
    section43SuccRightEtaCLM d n m ξ =
      -(∑ i : Fin ((n + (m + 1)) * (d + 1)),
          section43SuccRightTimeShiftFlatDirection d n m i * ξ i) /
        (2 * Real.pi) := by
  simp [section43SuccRightEtaCLM, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm]

/-- The branchwise cumulative-tail OS I `(4.24)` product, made Schwartz by the
total-momentum cutoff when `0 < n` and by the zero-left visible product when
`n = 0`. -/
noncomputable def section43OS24CumulativeTailProduct
    (d : ℕ) [NeZero d] :
    (n m : ℕ) →
      SchwartzNPoint d n → SchwartzNPoint d (m + 1) →
        SchwartzMap (NPointDomain d (n + (m + 1))) ℂ
  | 0, m, φ, ψ =>
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (section43CastNPointCLE d (Nat.zero_add (m + 1)))
        (section43VisibleProductZeroLeftSchwartz d m φ ψ)
  | n + 1, m, φ, ψ =>
      section43TotalMomentumCutoffSchwartz d (n + 1) m (Nat.succ_pos n) φ ψ

/-- The cumulative-tail product pulled back to flat frequency coordinates. -/
noncomputable def section43OS24FlatBaseKernel_succRight
    (d n m : ℕ) [NeZero d]
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1)) :
    SchwartzMap (Fin ((n + (m + 1)) * (d + 1)) → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (section43CumulativeTailMomentumCLE d (n + (m + 1)))
    (section43OS24CumulativeTailProduct d n m φ ψ)

@[simp] theorem section43OS24FlatBaseKernel_succRight_apply
    (d n m : ℕ) [NeZero d]
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d (m + 1))
    (ξ : Fin ((n + (m + 1)) * (d + 1)) → ℝ) :
    section43OS24FlatBaseKernel_succRight d n m φ ψ ξ =
      section43OS24CumulativeTailProduct d n m φ ψ
        (section43CumulativeTailMomentumCLE d (n + (m + 1)) ξ) := by
  simp [section43OS24FlatBaseKernel_succRight,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

end OSReconstruction
