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
    dsimp only
    rw [tipVolume_event D hw hpos hp, tipChart_event]
  rw [hae, integral_nullPoint_eq hF]
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [tipDensity]
  ring

theorem expected_combination_eq_layerMean (D : Diamond) {w φ : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ → Ω → ℝ}
    (hint : ∀ k, Integrable (N k) P)
    (hmean : ∀ k, (∫ ω, N k ω ∂P) = ρ * ∫ y, φ y *
      ((ρ * tipVolume D w y) ^ k / (k.factorial : ℝ) * Real.exp (-(ρ * tipVolume D w y)))
        ∂curvedVolume D w) :
    (∫ ω, 2 * ρ * (-φ D.future + 2 * N 0 ω - 4 * N 1 ω + 2 * N 2 ω) ∂P) =
      layerMean (tipDensity D w) (fun q => φ (tipChart D q)) ρ := by
  have hc := (contDiff_tipChart D).continuous
  have ha : Continuous (tipDensity D w) := continuous_const.mul (hw.comp hc)
  have h0 := (hint 0).const_mul 2
  have h1 := (hint 1).const_mul 4
  have h2 := (hint 2).const_mul 2
  have hcst := integrable_const (μ := P) (-φ D.future)
  have h01 : Integrable (fun ω => -φ D.future + 2 * N 0 ω) P := hcst.add h0
  have h012 : Integrable (fun ω => -φ D.future + 2 * N 0 ω - 4 * N 1 ω) P := h01.sub h1
  rw [integral_const_mul, integral_add h012 h2, integral_sub h01 h1, integral_add hcst h0,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hmean 0, hmean 1, hmean 2]
  have hk : ∀ k : ℕ, Continuous (fun x : ℝ =>
      (ρ * x) ^ k / (k.factorial : ℝ) * Real.exp (-(ρ * x))) := fun k => by fun_prop
  have hform : ∀ k : ℕ, (∫ y, φ y *
      ((ρ * tipVolume D w y) ^ k / (k.factorial : ℝ) * Real.exp (-(ρ * tipVolume D w y)))
        ∂curvedVolume D w) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        φ (tipChart D (s, t)) * tipDensity D w (s, t) *
          ((ρ * boxVol (tipDensity D w) s t) ^ k / (k.factorial : ℝ) *
            Real.exp (-(ρ * boxVol (tipDensity D w) s t))) := fun k =>
    integral_comp_tipVolume D hw hpos hφ (hk k)
  rw [hform 0, hform 1, hform 2]
  set A : ℕ → ℝ × ℝ → ℝ := fun k q => φ (tipChart D q) * tipDensity D w q *
    ((ρ * boxVol (tipDensity D w) q.1 q.2) ^ k / (k.factorial : ℝ) *
      Real.exp (-(ρ * boxVol (tipDensity D w) q.1 q.2)))
  have hA : ∀ k, Continuous (A k) := fun k =>
    ((hφ.comp hc).mul ha).mul ((hk k).comp (continuous_boxVol ha))
  have hAin : ∀ k (s : ℝ), IntervalIntegrable (fun t => A k (s, t)) volume 0 1 := fun k s =>
    ((hA k).comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable 0 1
  have hAout : ∀ k, IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, A k (s, t)) volume 0 1 :=
    fun k => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t : ℝ => A k (s, t)) (hA k) 0 1).intervalIntegrable 0 1
  have hcomb : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      φ (tipChart D (s, t)) * tipDensity D w (s, t) *
        layerK (ρ * boxVol (tipDensity D w) s t)) =
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A 0 (s, t)) -
        2 * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A 1 (s, t)) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A 2 (s, t) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hAout 0) ((hAout 1).const_mul 2),
      ← intervalIntegral.integral_add ((hAout 0).sub ((hAout 1).const_mul 2)) (hAout 2)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hAin 0 s) ((hAin 1 s).const_mul 2),
      ← intervalIntegral.integral_add ((hAin 0 s).sub ((hAin 1 s).const_mul 2)) (hAin 2 s)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [A, layerK, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul]
    ring
  dsimp only [layerMean]
  rw [hcomb, tipChart_zero]
  simp only [A]
  ring

end PhysProof.Pregeometry.ConformallyFlatDiamond
