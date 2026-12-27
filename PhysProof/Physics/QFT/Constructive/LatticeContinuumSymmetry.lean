import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.HypercubicRotationDensity
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Util.AssertNoSorry

/-! Lattice continuum symmetry — A convergent, uniformly bounded, hypercubic invariant lattice family gains all translations, and all of E(d) if one irrational rotation is restored. Convergence and that rotation are hypotheses. -/

open Filter Topology SchwartzMap

namespace PhysProof.Constructive.LatticeContinuum

variable {n d : ℕ} {ι : Type*} {l : Filter ι}

noncomputable def latticeVector (a : ℝ) (b : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => a * (b i : ℝ)

theorem latticeVector_apply (a : ℝ) (b : Fin d → ℤ) (i : Fin d) :
    latticeVector a b i = a * (b i : ℝ) := rfl

def IsLatticeTranslationInvariant (a : ℝ) (S : NPointTest n d → ℂ) : Prop :=
  ∀ (b : Fin d → ℤ) (f : NPointTest n d), S (translateTest n (latticeVector a b) f) = S f

def IsTranslationInvariant (S : NPointTest n d → ℂ) : Prop :=
  ∀ (b : EuclideanSpace ℝ (Fin d)) (f : NPointTest n d), S (translateTest n b f) = S f

def IsHypercubicInvariant (S : NPointTest n d → ℂ) : Prop :=
  ∀ R ∈ hypercubicGroup d, ∀ f : NPointTest n d, S (rotateTest n R f) = S f

def IsEuclideanInvariant (S : NPointTest n d → ℂ) : Prop :=
  ∀ (R : OrthogonalMatrix d) (b : EuclideanSpace ℝ (Fin d)) (f : NPointTest n d),
    S (translateTest n b (rotateTest n R f)) = S f

noncomputable def latticeSmear (n d : ℕ) (a : ℝ) (G : (Fin n → Fin d → ℤ) → ℂ)
    (f : NPointTest n d) : ℂ :=
  (a : ℂ) ^ (n * d) * ∑' x : Fin n → Fin d → ℤ, G x * f fun k => latticeVector a (x k)

theorem latticeSmear_translation_invariant (a : ℝ) (G : (Fin n → Fin d → ℤ) → ℂ)
    (hG : ∀ (b : Fin d → ℤ) x, G (fun k => x k + b) = G x) :
    IsLatticeTranslationInvariant a (latticeSmear n d a G) := by
  intro b f
  unfold latticeSmear
  congr 1
  rw [← (Equiv.addRight (fun _ : Fin n => b)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [translateTest_apply]
  have h1 : G (Equiv.addRight (fun _ : Fin n => b) x) = G x := hG b x
  rw [h1]
  congr 2
  funext k
  ext i
  simp only [PiLp.sub_apply, latticeVector_apply, Equiv.coe_addRight, Pi.add_apply]
  push_cast
  ring

theorem exists_hypercubic_site {R : OrthogonalMatrix d} (hR : R ∈ hypercubicGroup d)
    (x : Fin d → ℤ) : ∃ y : Fin d → ℤ, ∀ a : ℝ,
      rotatePoint R (latticeVector a x) = latticeVector a y := by
  choose m hm using hR
  refine ⟨fun i => ∑ j, m i j * x j, fun a => ?_⟩
  ext i
  rw [rotatePoint_apply, latticeVector_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticeVector_apply, hm]
  ring

theorem latticeVector_one_injective : Function.Injective (latticeVector (d := d) 1) := by
  intro x y h
  funext i
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
  simpa [latticeVector_apply] using h1

theorem latticeSmear_hypercubic_invariant (a : ℝ) (G : (Fin n → Fin d → ℤ) → ℂ)
    (hG : ∀ R ∈ hypercubicGroup d, ∀ x y : Fin n → Fin d → ℤ,
      (∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) → G y = G x) :
    IsHypercubicInvariant (latticeSmear n d a G) := by
  intro R hR f
  choose e he using fun x => exists_hypercubic_site hR x
  choose e' he' using fun x => exists_hypercubic_site ((hypercubicGroup d).inv_mem hR) x
  have h1 : ∀ x, e' (e x) = x := fun x => latticeVector_one_injective <| by
    rw [← he', ← he, ← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
  have h2 : ∀ x, e (e' x) = x := fun x => latticeVector_one_injective <| by
    rw [← he, ← he', ← rotatePoint_mul, mul_inv_cancel, rotatePoint_one]
  let E : (Fin n → Fin d → ℤ) ≃ (Fin n → Fin d → ℤ) :=
    { toFun := fun x k => e (x k)
      invFun := fun x k => e' (x k)
      left_inv := fun x => funext fun k => h1 (x k)
      right_inv := fun x => funext fun k => h2 (x k) }
  unfold latticeSmear
  congr 1
  rw [← E.tsum_eq fun x => G x * f fun k => latticeVector a (x k)]
  refine tsum_congr fun x => ?_
  have h3 : G (E x) = G x := hG R hR x (E x) fun k => (he (x k) 1).symm
  rw [h3, rotateTest_apply]
  congr 2
  funext k
  exact he (x k) a

section Limit

variable {T : ι → NPointTest n d →ₗ[ℂ] ℂ} {S : NPointTest n d → ℂ} [l.NeBot]

theorem limit_dist_le (p : Seminorm ℂ (NPointTest n d))
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) (f g : NPointTest n d) :
    ‖S f - S g‖ ≤ p (f - g) := by
  refine le_of_tendsto ((hlim f).sub (hlim g)).norm ?_
  filter_upwards [hbound] with i hi
  rw [← map_sub]
  exact hi _

theorem continuous_of_seminorm_dist (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (h : ∀ f g, ‖S f - S g‖ ≤ p (f - g)) : Continuous S := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun g => p (g - f)) (𝓝 f) (𝓝 0) := by
    have h2 : Continuous fun g => p (g - f) := hp.comp (continuous_id.sub continuous_const)
    simpa using h2.tendsto f
  exact squeeze_zero (fun _ => norm_nonneg _) (fun g => h g f) h1

theorem lattice_limit_is_tempered (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) :
    ∃ L : NPointTest n d →L[ℂ] ℂ, ∀ f, L f = S f :=
  ⟨{ toFun := S
     map_add' := fun f g => tendsto_nhds_unique (hlim (f + g)) <| by
       simpa only [map_add] using (hlim f).add (hlim g)
     map_smul' := fun c f => tendsto_nhds_unique (hlim (c • f)) <| by
       simp only [map_smul]
       exact (hlim f).const_smul c
     cont := continuous_of_seminorm_dist p hp (limit_dist_le p hbound hlim) }, fun _ => rfl⟩

theorem tendsto_latticeVector_floor {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    (ha0 : ∀ᶠ i in l, a i ≠ 0) (b : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => latticeVector (a i) fun j => ⌊b j / a i⌋) l (𝓝 b) := by
  have h : Tendsto (fun i => fun j => a i * (⌊b j / a i⌋ : ℝ)) l (𝓝 fun j => b j) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using ha.norm)
    filter_upwards [ha0] with i hi
    have h1 : a i * (⌊b j / a i⌋ : ℝ) - b j = -(a i * Int.fract (b j / a i)) := by
      rw [← Int.self_sub_floor]
      field_simp
      ring
    rw [h1, norm_neg, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

theorem continuum_limit_translation_invariant {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    (ha0 : ∀ᶠ i in l, a i ≠ 0) (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (htrans : ∀ᶠ i in l, IsLatticeTranslationInvariant (a i) (T i))
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsTranslationInvariant S := by
  intro b f
  set β : ι → EuclideanSpace ℝ (Fin d) := fun i => latticeVector (a i) fun j => ⌊b j / a i⌋
  have hβ : Tendsto β l (𝓝 b) := tendsto_latticeVector_floor ha ha0 b
  have hp0 : Tendsto (fun i => p (translateTest n b f - translateTest n (β i) f)) l (𝓝 0) := by
    have hc : Continuous fun c => p (translateTest n b f - translateTest n c f) :=
      hp.comp (continuous_const.sub (continuous_translateTest f))
    have h1 := (hc.tendsto b).comp hβ
    simpa [Function.comp_def] using h1
  have hdiff : Tendsto (fun i => T i (translateTest n b f) - T i f) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hp0
    filter_upwards [hbound, htrans] with i hi hti
    rw [← hti (fun j => ⌊b j / a i⌋) f, ← map_sub]
    exact hi _
  exact sub_eq_zero.1 (tendsto_nhds_unique ((hlim _).sub (hlim f)) hdiff)

omit [l.NeBot] in
theorem tendsto_zero_of_rate {u : ι → ℂ} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∃ C : ℝ, ∀ᶠ i in l, ‖u i‖ ≤ C * r i) : Tendsto u l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  exact squeeze_zero_norm' hC (by simpa using hr.const_mul C)

theorem continuum_limit_hypercubic_invariant
    (hcube : ∀ᶠ i in l, IsHypercubicInvariant (T i))
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsHypercubicInvariant S := by
  intro R hR f
  refine tendsto_nhds_unique (hlim _) ((hlim f).congr' ?_)
  filter_upwards [hcube] with i hi
  exact (hi R hR f).symm

theorem continuum_limit_rotation_restored (R : OrthogonalMatrix d) {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0))
    (hbreak : ∀ f, ∃ C : ℝ, ∀ᶠ i in l, ‖T i (rotateTest n R f) - T i f‖ ≤ C * r i)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) (f : NPointTest n d) :
    S (rotateTest n R f) = S f :=
  sub_eq_zero.1 (tendsto_nhds_unique ((hlim _).sub (hlim f))
    (tendsto_zero_of_rate hr (hbreak f)))

end Limit

def rotationStabilizer (S : NPointTest n d → ℂ) : Subgroup (OrthogonalMatrix d) where
  carrier := {R | ∀ f, S (rotateTest n R f) = S f}
  mul_mem' := by
    intro R R' hR hR' f
    rw [rotateTest_mul, hR', hR]
  one_mem' := fun f => by rw [rotateTest_one]
  inv_mem' := by
    intro R hR f
    rw [← hR (rotateTest n R⁻¹ f), ← rotateTest_mul, inv_mul_cancel, rotateTest_one]

theorem isClosed_rotationStabilizer {S : NPointTest n d → ℂ} (hS : Continuous S) :
    IsClosed (rotationStabilizer S : Set (OrthogonalMatrix d)) := by
  have h : (rotationStabilizer S : Set (OrthogonalMatrix d)) =
      ⋂ f, {R | S (rotateTest n R f) = S f} := by
    ext R
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun f =>
    isClosed_eq (hS.comp (continuous_rotateTest f)) continuous_const

theorem euclidean_of_translation_of_rotation {S : NPointTest n d → ℂ}
    (ht : IsTranslationInvariant S) (hr : rotationStabilizer S = ⊤) :
    IsEuclideanInvariant S := by
  intro R b f
  rw [ht]
  have hR : R ∈ rotationStabilizer S := hr ▸ Subgroup.mem_top R
  exact hR f

theorem euclidean_of_hypercubic_of_irrational_rotation {S : NPointTest n d → ℂ}
    (hS : Continuous S) (ht : IsTranslationInvariant S) (hcube : IsHypercubicInvariant S)
    {i j : Fin d} (hij : i ≠ j) {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    (hrot : ∀ f, S (rotateTest n (planeRotation hij θ) f) = S f) : IsEuclideanInvariant S :=
  euclidean_of_translation_of_rotation ht <|
    closed_subgroup_eq_top_of_hypercubic_of_irrational_rotation _
      (isClosed_rotationStabilizer hS) (fun R hR => hcube R hR) hij hθ hrot

theorem continuum_limit_euclidean_of_one_rotation_restored [l.NeBot]
    {T : ι → NPointTest n d →ₗ[ℂ] ℂ} {S : NPointTest n d → ℂ}
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ᶠ i in l, a i ≠ 0)
    (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (htrans : ∀ᶠ i in l, IsLatticeTranslationInvariant (a i) (T i))
    (hcube : ∀ᶠ i in l, IsHypercubicInvariant (T i))
    {j k : Fin d} (hjk : j ≠ k) {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hbreak : ∀ f, ∃ C : ℝ, ∀ᶠ i in l,
      ‖T i (rotateTest n (planeRotation hjk θ) f) - T i f‖ ≤ C * r i)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsEuclideanInvariant S :=
  euclidean_of_hypercubic_of_irrational_rotation
    (continuous_of_seminorm_dist p hp (limit_dist_le p hbound hlim))
    (continuum_limit_translation_invariant ha ha0 p hp hbound htrans hlim)
    (continuum_limit_hypercubic_invariant hcube hlim) hjk hθ
    (continuum_limit_rotation_restored _ hr hbreak hlim)

theorem lattice_correlator_limit_euclidean_of_one_rotation_restored [l.NeBot]
    {T : ι → NPointTest n d →ₗ[ℂ] ℂ} {S : NPointTest n d → ℂ}
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ᶠ i in l, a i ≠ 0)
    (G : ι → (Fin n → Fin d → ℤ) → ℂ)
    (hT : ∀ i f, T i f = latticeSmear n d (a i) (G i) f)
    (hGtrans : ∀ i (b : Fin d → ℤ) x, G i (fun k => x k + b) = G i x)
    (hGcube : ∀ i, ∀ R ∈ hypercubicGroup d, ∀ x y : Fin n → Fin d → ℤ,
      (∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) → G i y = G i x)
    (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    {j k : Fin d} (hjk : j ≠ k) {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hbreak : ∀ f, ∃ C : ℝ, ∀ᶠ i in l,
      ‖T i (rotateTest n (planeRotation hjk θ) f) - T i f‖ ≤ C * r i)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsEuclideanInvariant S :=
  continuum_limit_euclidean_of_one_rotation_restored ha ha0 p hp hbound
    (Eventually.of_forall fun i b f => by
      rw [hT, hT]
      exact latticeSmear_translation_invariant (a i) (G i) (hGtrans i) b f)
    (Eventually.of_forall fun i R hR f => by
      rw [hT, hT]
      exact latticeSmear_hypercubic_invariant (a i) (G i) (hGcube i) R hR f)
    hjk hθ hr hbreak hlim

assert_no_sorry continuum_limit_translation_invariant
assert_no_sorry lattice_limit_is_tempered
assert_no_sorry continuum_limit_euclidean_of_one_rotation_restored
assert_no_sorry lattice_correlator_limit_euclidean_of_one_rotation_restored
assert_pure_kernel continuum_limit_translation_invariant
assert_pure_kernel lattice_limit_is_tempered
assert_pure_kernel continuum_limit_euclidean_of_one_rotation_restored
assert_pure_kernel lattice_correlator_limit_euclidean_of_one_rotation_restored

end PhysProof.Constructive.LatticeContinuum
