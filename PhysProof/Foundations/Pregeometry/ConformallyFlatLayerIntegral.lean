import PhysProof.Foundations.Pregeometry.ConformallyFlatGeometry

/-! From layer means to one integral: if three random layer sums have the Poisson layer means for the volume `w · (-dt² + dx²)` of a 1+1D diamond, the mean of the 2D Benincasa–Dowker combination at the tip is `layerMean`. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff unitInterval ENNReal NNReal

namespace PhysProof.Pregeometry.ConformallyFlatDiamond

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open BenincasaDowkerTwoDimensionalIntegrals BenincasaDowkerTwoDimensionalLimit
open ConformallyFlatLayer

def tipVolume (D : Diamond) (w : Event → ℝ) (y : Event) : ℝ :=
  (curvedVolume D w).real {z | Precedes y z ∧ Precedes z D.future}

theorem nullPoint_interior_ae : ∀ᵐ p : NullPoint ∂volume, p.1 < 1 ∧ p.2 < 1 := by
  have h1 : (volume : Measure I) {1} = 0 := by simp
  have hlt1 : ∀ᵐ u : I ∂volume, u < 1 := by
    have hne : ∀ᵐ u : I ∂volume, u ≠ 1 := measure_eq_zero_iff_ae_notMem.mp h1
    filter_upwards [hne] with u hu
    exact lt_of_le_of_ne u.property.2 hu
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure I))
    (ν := (volume : Measure I))).ae hlt1
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))
    (ν := (volume : Measure I))).ae hlt1
  filter_upwards [hfst, hsnd] with p hp1 hp2
  exact ⟨hp1, hp2⟩

theorem tipVolume_event (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) {p : NullPoint} (hp : p.1 < 1 ∧ p.2 < 1) :
    tipVolume D w (D.event p) =
      boxVol (tipDensity D w) (1 - (p.1 : ℝ)) (1 - (p.2 : ℝ)) := by
  have h1 : (p.1 : ℝ) < 1 := hp.1
  have h2 : (p.2 : ℝ) < 1 := hp.2
  have h := curvedVolume_real_past D hw hpos (s := 1 - (p.1 : ℝ)) (t := 1 - (p.2 : ℝ))
    (by linarith) (by linarith) (by linarith [p.1.property.1]) (by linarith [p.2.property.1])
  rwa [tipChart_event] at h

theorem integral_comp_tipVolume (D : Diamond) {w φ : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ y, φ y * g (tipVolume D w y) ∂curvedVolume D w) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        φ (tipChart D (s, t)) * tipDensity D w (s, t) * g (boxVol (tipDensity D w) s t) := by
  have hc := (contDiff_tipChart D).continuous
  have ha : Continuous (tipDensity D w) := continuous_const.mul (hw.comp hc)
  have hF : Continuous (fun q : ℝ × ℝ => w (tipChart D q) *
      (φ (tipChart D q) * g (boxVol (tipDensity D w) q.1 q.2))) :=
    (hw.comp hc).mul ((hφ.comp hc).mul (hg.comp (continuous_boxVol ha)))
  rw [integral_curvedVolume D hw hpos, setIntegral_region_eq]
  have hae : (∫ p : NullPoint, w (D.event p) * (φ (D.event p) * g (tipVolume D w (D.event p)))) =
      ∫ p : NullPoint, (fun q : ℝ × ℝ => w (tipChart D q) *
        (φ (tipChart D q) * g (boxVol (tipDensity D w) q.1 q.2)))
          (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [nullPoint_interior_ae] with p hp
    rw [tipVolume_event D hw hpos hp, tipChart_event]
  rw [hae, integral_nullPoint_eq hF]
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [tipDensity]
  ring

theorem doubleIntegral_combination {A B C : ℝ × ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (A (s, t) - 2 * B (s, t) + C (s, t))) =
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A (s, t)) -
        2 * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, B (s, t)) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, C (s, t) := by
  have hin : ∀ {E : ℝ × ℝ → ℝ}, Continuous E → ∀ s : ℝ,
      IntervalIntegrable (fun t => E (s, t)) volume 0 1 := fun hE s =>
    (hE.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable 0 1
  have hout : ∀ {E : ℝ × ℝ → ℝ}, Continuous E →
      IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, E (s, t)) volume 0 1 := fun {E} hE =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t : ℝ => E (s, t)) hE 0 1).intervalIntegrable 0 1
  have h : ∀ s : ℝ, (∫ t in (0 : ℝ)..1, (A (s, t) - 2 * B (s, t) + C (s, t))) =
      (∫ t in (0 : ℝ)..1, A (s, t)) - 2 * (∫ t in (0 : ℝ)..1, B (s, t)) +
        ∫ t in (0 : ℝ)..1, C (s, t) := fun s => by
    rw [intervalIntegral.integral_add ((hin hA s).sub ((hin hB s).const_mul 2)) (hin hC s),
      intervalIntegral.integral_sub (hin hA s) ((hin hB s).const_mul 2),
      intervalIntegral.integral_const_mul]
  simp only [h]
  rw [intervalIntegral.integral_add ((hout hA).sub ((hout hB).const_mul 2)) (hout hC),
    intervalIntegral.integral_sub (hout hA) ((hout hB).const_mul 2),
    intervalIntegral.integral_const_mul]

def layerWeight (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (ρ * x) ^ k / (k.factorial : ℝ) * Real.exp (-(ρ * x))

theorem continuous_layerWeight (ρ : ℝ) (k : ℕ) : Continuous (layerWeight ρ k) := by
  unfold layerWeight
  fun_prop

theorem layerWeight_combination (ρ x : ℝ) :
    layerWeight ρ 0 x - 2 * layerWeight ρ 1 x + layerWeight ρ 2 x = layerK (ρ * x) := by
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  simp only [layerWeight, layerK, h2, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, one_mul]
  ring

def layerMoment (D : Diamond) (w φ : Event → ℝ) (ρ : ℝ) (k : ℕ) : ℝ :=
  ∫ y, φ y * layerWeight ρ k (tipVolume D w y) ∂curvedVolume D w

theorem layerMoment_combination (D : Diamond) {w φ : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) (ρ : ℝ) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, φ (tipChart D (s, t)) * tipDensity D w (s, t) *
      layerK (ρ * boxVol (tipDensity D w) s t)) =
      layerMoment D w φ ρ 0 - 2 * layerMoment D w φ ρ 1 + layerMoment D w φ ρ 2 := by
  have hc := (contDiff_tipChart D).continuous
  have ha : Continuous (tipDensity D w) := continuous_const.mul (hw.comp hc)
  have hA : ∀ k, Continuous (fun q : ℝ × ℝ => φ (tipChart D q) * tipDensity D w q *
      layerWeight ρ k (boxVol (tipDensity D w) q.1 q.2)) := fun k =>
    ((hφ.comp hc).mul ha).mul ((continuous_layerWeight ρ k).comp (continuous_boxVol ha))
  have hm : ∀ k, layerMoment D w φ ρ k = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      φ (tipChart D (s, t)) * tipDensity D w (s, t) *
        layerWeight ρ k (boxVol (tipDensity D w) s t) := fun k =>
    integral_comp_tipVolume D hw hpos hφ (continuous_layerWeight ρ k)
  rw [hm 0, hm 1, hm 2]
  have h := doubleIntegral_combination (hA 0) (hA 1) (hA 2)
  dsimp only at h
  rw [← h]
  have hpt : ∀ s t : ℝ, φ (tipChart D (s, t)) * tipDensity D w (s, t) *
      layerK (ρ * boxVol (tipDensity D w) s t) =
      φ (tipChart D (s, t)) * tipDensity D w (s, t) *
        layerWeight ρ 0 (boxVol (tipDensity D w) s t) -
      2 * (φ (tipChart D (s, t)) * tipDensity D w (s, t) *
        layerWeight ρ 1 (boxVol (tipDensity D w) s t)) +
      φ (tipChart D (s, t)) * tipDensity D w (s, t) *
        layerWeight ρ 2 (boxVol (tipDensity D w) s t) := fun s t => by
    rw [← layerWeight_combination]
    ring
  simp only [hpt]

theorem expected_combination_eq_layerMean (D : Diamond) {w φ : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ → Ω → ℝ}
    (hint : ∀ k, Integrable (N k) P)
    (hmean : ∀ k, (∫ ζ, N k ζ ∂P) = ρ * layerMoment D w φ ρ k) :
    (∫ ζ, 2 * ρ * (-φ D.future + 2 * N 0 ζ - 4 * N 1 ζ + 2 * N 2 ζ) ∂P) =
      layerMean (tipDensity D w) (fun q => φ (tipChart D q)) ρ := by
  have h0 := (hint 0).const_mul 2
  have h1 := (hint 1).const_mul 4
  have h2 := (hint 2).const_mul 2
  have hcst := integrable_const (μ := P) (-φ D.future)
  have h01 : Integrable (fun ζ => -φ D.future + 2 * N 0 ζ) P := hcst.add h0
  have h012 : Integrable (fun ζ => -φ D.future + 2 * N 0 ζ - 4 * N 1 ζ) P := h01.sub h1
  have hR : layerMean (tipDensity D w) (fun q => φ (tipChart D q)) ρ =
      -2 * ρ * φ D.future + 4 * ρ ^ 2 *
        (layerMoment D w φ ρ 0 - 2 * layerMoment D w φ ρ 1 + layerMoment D w φ ρ 2) := by
    have h3 : φ (tipChart D (0, 0)) = φ D.future := congrArg φ (tipChart_zero D)
    rw [← layerMoment_combination D hw hpos hφ ρ, ← h3, layerMean]
  rw [hR, integral_const_mul, integral_add h012 h2, integral_sub h01 h1, integral_add hcst h0,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hmean 0, hmean 1, hmean 2]
  ring

end PhysProof.Pregeometry.ConformallyFlatDiamond
