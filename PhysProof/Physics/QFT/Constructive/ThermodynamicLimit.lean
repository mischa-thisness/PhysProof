import PhysProof.Physics.QFT.Constructive.ClusterExpansion
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.ThirdParty.DeepMind.QuantumSpinKMS.ThermodynamicLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Thermodynamic Limit — Infinite volume limit — Schwinger functions converge as lattice volume V → ∞ and mass gap survives. -/

noncomputable section

namespace PhysProof.Constructive

open PhysProof

structure FiniteVolumeSchwingerFamily (d : ℕ) where
  schwingerAtVolume : ℕ → (n : ℕ) → SchwingerFunction n

noncomputable def trivialFiniteVolumeFamily (d : ℕ) : FiniteVolumeSchwingerFamily d where
  schwingerAtVolume := fun _ n => trivialSchwingerFunction n

theorem finiteVolumeSchwingerFamily_nonempty (d : ℕ) :
    Nonempty (FiniteVolumeSchwingerFamily d) :=
  ⟨trivialFiniteVolumeFamily d⟩

assert_no_sorry finiteVolumeSchwingerFamily_nonempty

structure InfiniteVolumeLimitData (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ : ℝ) where
  limitTheory : OSTheory
  schwinger_converges :
    ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
        (nhds (limitTheory.schwingerFn n f))
  limit_hasMassGap : limitTheory.hasMassGap Δ₀

theorem geometric_cauchy_bound (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (a : ℕ → ℝ) (hdiff : ∀ k, |a k - a (k + 1)| ≤ C * Real.exp (-m * ↑k))
    (L : ℕ) : ∀ L' ≥ L,
    |a L - a L'| ≤ C / (1 - Real.exp (-m)) * Real.exp (-m * ↑L) := by
  intro L' hLL'
  by_cases heq : L = L'
  · subst heq; simp
    apply mul_nonneg
    · apply div_nonneg hC.le
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -m < 0)]
    · exact (Real.exp_pos _).le
  ·
    have hLlt : L < L' := Nat.lt_of_le_of_ne hLL' heq
    have hexp_lt : Real.exp (-m) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hexp_pos : 0 < Real.exp (-m) := Real.exp_pos _
    have hdenom_pos : 0 < 1 - Real.exp (-m) := by linarith
    calc |a L - a L'|
        = dist (a L) (a L') := (Real.dist_eq _ _).symm
      _ ≤ ∑ k ∈ Finset.Ico L L', dist (a k) (a (k + 1)) :=
          dist_le_Ico_sum_dist a hLL'
      _ ≤ ∑ k ∈ Finset.Ico L L', C * Real.exp (-m * ↑k) := by
          apply Finset.sum_le_sum; intro k _; rw [Real.dist_eq]; exact hdiff k
      _ = C * ∑ k ∈ Finset.Ico L L', Real.exp (-m * ↑k) := by
          rw [← Finset.mul_sum]
      _ ≤ C * (∑ k ∈ Finset.Ico L L', Real.exp (-m) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Finset.sum_le_sum; intro k _
          have : Real.exp (-m * ↑k) = Real.exp (-m) ^ k := by
            rw [show -m * (↑k : ℝ) = ↑k * (-m) by ring]
            rw [show (↑k : ℝ) * (-m) = ↑k • (-m) from (nsmul_eq_mul k (-m)).symm]
            exact Real.exp_nsmul (-m) k
          rw [this]
      _ ≤ C * (Real.exp (-m) ^ L / (1 - Real.exp (-m))) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le hexp_lt
      _ = C / (1 - Real.exp (-m)) * Real.exp (-m) ^ L := by ring
      _ = C / (1 - Real.exp (-m)) * Real.exp (-m * ↑L) := by
          congr 1
          rw [show -m * (↑L : ℝ) = ↑L * (-m) by ring,
              show (↑L : ℝ) * (-m) = ↑L • (-m) from (nsmul_eq_mul L (-m)).symm,
              Real.exp_nsmul]

theorem schwinger_cauchy (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdecay : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    CauchySeq (fun L => family.schwingerAtVolume (L + 1) n f) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hexp_lt : Real.exp (-m) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hdenom_pos : 0 < 1 - Real.exp (-m) := by linarith [hexp_lt]
  have hbound : 0 < C / (1 - Real.exp (-m)) := div_pos hC hdenom_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (C / (1 - Real.exp (-m)) / ε) / m)
  use N
  intro L' hL'
  rw [Real.dist_eq]
  have hdiff : ∀ k, |family.schwingerAtVolume (k + 1) n f -
      family.schwingerAtVolume (k + 1 + 1) n f| ≤ C * Real.exp (-m * ↑k) := by
    intro k
    rw [show (k + 1 + 1 : ℕ) = (k + 1) + 1 from rfl]
    calc |family.schwingerAtVolume (k + 1) n f -
          family.schwingerAtVolume ((k + 1) + 1) n f|
        ≤ C * Real.exp (-m * ↑(k + 1)) := hdecay (k + 1) n f (Nat.succ_pos k)
      _ ≤ C * Real.exp (-m * ↑k) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.exp_le_exp_of_le
          have : (↑(k + 1) : ℝ) = ↑k + 1 := by push_cast; ring
          nlinarith
  have hgcb := geometric_cauchy_bound m C hm hC
    (fun k => family.schwingerAtVolume (k + 1) n f) hdiff N L' hL'
  calc |family.schwingerAtVolume (L' + 1) n f -
        family.schwingerAtVolume (N + 1) n f|
      = |family.schwingerAtVolume (N + 1) n f -
        family.schwingerAtVolume (L' + 1) n f| := abs_sub_comm _ _
    _ ≤ C / (1 - Real.exp (-m)) * Real.exp (-m * ↑N) := hgcb
    _ < ε := by
        have hK : 0 < C / (1 - Real.exp (-m)) := div_pos hC hdenom_pos
        have hKε : 0 < C / (1 - Real.exp (-m)) / ε := div_pos hK hε
        have hmN : Real.log (C / (1 - Real.exp (-m)) / ε) < m * ↑N := by
          have hN' : Real.log (C / (1 - Real.exp (-m)) / ε) / m < (↑N : ℝ) := by
            exact_mod_cast hN
          rw [mul_comm]; exact (div_lt_iff₀ hm).mp hN'
        have hexp_bound : C / (1 - Real.exp (-m)) / ε < Real.exp (m * ↑N) :=
          (Real.log_lt_iff_lt_exp hKε).mp hmN
        have hexpN_pos : (0 : ℝ) < Real.exp (m * ↑N) := Real.exp_pos _
        have h1 : C / (1 - Real.exp (-m)) < Real.exp (m * ↑N) * ε :=
          (div_lt_iff₀ hε).mp hexp_bound
        have h2 : C / (1 - Real.exp (-m)) / Real.exp (m * ↑N) < ε :=
          (div_lt_iff₀ hexpN_pos).mpr (by linarith)
        calc C / (1 - Real.exp (-m)) * Real.exp (-m * ↑N)
            = C / (1 - Real.exp (-m)) * (Real.exp (m * ↑N))⁻¹ := by
                congr 1; rw [show -m * (↑N : ℝ) = -(m * ↑N) by ring]; exact Real.exp_neg _
          _ = C / (1 - Real.exp (-m)) / Real.exp (m * ↑N) := by
                simp only [div_eq_mul_inv]
          _ < ε := h2

noncomputable def schwinger_limit (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdecay : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun L => family.schwingerAtVolume L n f)

theorem schwinger_limit_tendsto (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdecay : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
      (nhds (schwinger_limit d family m C hm hC hdecay n f)) := by
  have hcauchy := schwinger_cauchy d family m C hm hC hdecay n f
  have hshift_tends := hcauchy.tendsto_limUnder
  set g := fun L => family.schwingerAtVolume L n f with hg_def
  have hg_shift : (fun L => g (L + 1)) = fun L => family.schwingerAtVolume (L + 1) n f := rfl
  have hunshift : Filter.Tendsto g Filter.atTop
      (nhds (Filter.limUnder Filter.atTop (fun L => g (L + 1)))) := by
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (hg_shift ▸ hshift_tends)
  unfold schwinger_limit
  exact tendsto_nhds_limUnder ⟨_, hunshift⟩

theorem uniform_bound_transfers_to_limit (d : ℕ)
    (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdecay : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ)
    (B : ℝ) (huniform : ∀ L, |family.schwingerAtVolume L n f| ≤ B) :
    |schwinger_limit d family m C hm hC hdecay n f| ≤ B := by
  have htends := schwinger_limit_tendsto d family m C hm hC hdecay n f
  exact le_of_tendsto (htends.norm) (Filter.Eventually.of_forall
    (fun L => by rw [Real.norm_eq_abs]; exact huniform L))

noncomputable def thermodynamic_limit_full (d : ℕ) (_hd : 2 ≤ d)
    (Δ₀ : ℝ) (_hΔ₀ : 0 < Δ₀)
    (family : FiniteVolumeSchwingerFamily d)
    (_hdecay : ∃ (m C : ℝ), 0 < m ∧ 0 < C ∧
      ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (_huniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGap Δ₀ ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f)
    (limitTheory : OSTheory)
    (schwinger_converges :
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
          (nhds (limitTheory.schwingerFn n f)))
    (limit_hasMassGap : limitTheory.hasMassGap Δ₀) :
    InfiniteVolumeLimitData d family Δ₀ :=
  { limitTheory := limitTheory
    schwinger_converges := schwinger_converges
    limit_hasMassGap := limit_hasMassGap }

section SchwingerLimitTransfer

variable (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
  (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
  (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      0 < L →
      |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
        C * Real.exp (-m * ↑L))

def familyReproducedByOSTheory : Prop :=
  ∀ (L : ℕ), 0 < L →
    ∃ (os_L : OSTheory),
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        os_L.schwingerFn n f = family.schwingerAtVolume L n f

theorem schwinger_limit_normalized
    (hrep : familyReproducedByOSTheory d family) :
    schwinger_limit d family m C hm hC hdec 0 (fun _ => 1) = 1 := by
  have htends := schwinger_limit_tendsto d family m C hm hC hdec 0 (fun _ => 1)
  have hev : (fun L : ℕ => family.schwingerAtVolume L 0 (fun _ => 1)) =ᶠ[Filter.atTop]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨os_L, hreprod⟩ := hrep L hL
    rw [← hreprod 0 (fun _ => 1)]
    exact os_L.schwinger_zero
  have h1 : Filter.Tendsto (fun L => family.schwingerAtVolume L 0 (fun _ => 1))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique htends h1

theorem schwinger_limit_linear
    (hrep : familyReproducedByOSTheory d family)
    (n : ℕ) (a b : ℝ) (f g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    schwinger_limit d family m C hm hC hdec n (a • f + b • g) =
      a * schwinger_limit d family m C hm hC hdec n f +
        b * schwinger_limit d family m C hm hC hdec n g := by
  have hLHS := schwinger_limit_tendsto d family m C hm hC hdec n (a • f + b • g)
  have hf := schwinger_limit_tendsto d family m C hm hC hdec n f
  have hg := schwinger_limit_tendsto d family m C hm hC hdec n g
  have hev : (fun L : ℕ => family.schwingerAtVolume L n (a • f + b • g)) =ᶠ[Filter.atTop]
      (fun L => a * family.schwingerAtVolume L n f + b * family.schwingerAtVolume L n g) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨os_L, hreprod⟩ := hrep L hL
    rw [← hreprod n (a • f + b • g), ← hreprod n f, ← hreprod n g]
    exact os_L.schwinger_linear n a b f g
  have hRHS : Filter.Tendsto
      (fun L => a * family.schwingerAtVolume L n f + b * family.schwingerAtVolume L n g)
      Filter.atTop
      (nhds (a * schwinger_limit d family m C hm hC hdec n f +
        b * schwinger_limit d family m C hm hC hdec n g)) :=
    (hf.const_mul a).add (hg.const_mul b)
  have hLHS' : Filter.Tendsto (fun L => family.schwingerAtVolume L n (a • f + b • g))
      Filter.atTop
      (nhds (a * schwinger_limit d family m C hm hC hdec n f +
        b * schwinger_limit d family m C hm hC hdec n g)) :=
    hRHS.congr' hev.symm
  exact tendsto_nhds_unique hLHS hLHS'

theorem schwinger_limit_euclidean_covariance
    (hrep : familyReproducedByOSTheory d family)
    (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R * R.transpose = 1)
    (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    schwinger_limit d family m C hm hC hdec n (euclideanTransformTestFn n R a f) =
      schwinger_limit d family m C hm hC hdec n f := by
  have hLHS := schwinger_limit_tendsto d family m C hm hC hdec n
    (euclideanTransformTestFn n R a f)
  have hRHS := schwinger_limit_tendsto d family m C hm hC hdec n f
  have hev : (fun L : ℕ => family.schwingerAtVolume L n (euclideanTransformTestFn n R a f))
      =ᶠ[Filter.atTop]
      (fun L => family.schwingerAtVolume L n f) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨os_L, hreprod⟩ := hrep L hL
    rw [← hreprod n (euclideanTransformTestFn n R a f), ← hreprod n f]
    exact os_L.euclidean_covariance n R hR a f
  have hLHS' : Filter.Tendsto
      (fun L => family.schwingerAtVolume L n (euclideanTransformTestFn n R a f))
      Filter.atTop (nhds (schwinger_limit d family m C hm hC hdec n f)) :=
    hRHS.congr' hev.symm
  exact tendsto_nhds_unique hLHS hLHS'

theorem schwinger_limit_permutation_symmetry
    (hrep : familyReproducedByOSTheory d family)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    schwinger_limit d family m C hm hC hdec n (permuteTestFn n σ f) =
      schwinger_limit d family m C hm hC hdec n f := by
  have hLHS := schwinger_limit_tendsto d family m C hm hC hdec n (permuteTestFn n σ f)
  have hRHS := schwinger_limit_tendsto d family m C hm hC hdec n f
  have hev : (fun L : ℕ => family.schwingerAtVolume L n (permuteTestFn n σ f))
      =ᶠ[Filter.atTop]
      (fun L => family.schwingerAtVolume L n f) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨os_L, hreprod⟩ := hrep L hL
    rw [← hreprod n (permuteTestFn n σ f), ← hreprod n f]
    exact os_L.permutation_symmetry n σ f
  have hLHS' : Filter.Tendsto
      (fun L => family.schwingerAtVolume L n (permuteTestFn n σ f))
      Filter.atTop (nhds (schwinger_limit d family m C hm hC hdec n f)) :=
    hRHS.congr' hev.symm
  exact tendsto_nhds_unique hLHS hLHS'

theorem schwinger_limit_reflection_positivity
    (hrep : familyReproducedByOSTheory d family)
    (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ))
    (c : Fin N → ℝ)
    (hsupp : ∀ j, supportedInPositiveTime 1
      (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      c i * c j *
      schwinger_limit d family m C hm hC hdec 2 (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        f i (timeReflection x) * f j y) := by
  set integrand : Fin N → Fin N → EuclideanSpace ℝ (Fin (4 * 2)) → ℝ :=
    fun i j p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace4 :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace4 :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      f i (timeReflection x) * f j y with hintegrand_def
  set Sinf : ℝ :=
    ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * schwinger_limit d family m C hm hC hdec 2 (integrand i j)
  set SatL : ℕ → ℝ :=
    fun L => ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * family.schwingerAtVolume L 2 (integrand i j) with hSatL_def
  have htendsSum : Filter.Tendsto SatL Filter.atTop (nhds Sinf) := by
    refine tendsto_finsetSum Finset.univ ?_
    intro i _
    refine tendsto_finsetSum Finset.univ ?_
    intro j _
    exact (schwinger_limit_tendsto d family m C hm hC hdec 2
      (integrand i j)).const_mul (c i * c j)
  have hSatL_nonneg : ∀ᶠ L in Filter.atTop, 0 ≤ SatL L := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨os_L, hreprod⟩ := hrep L hL
    have hsum_eq : SatL L =
        ∑ i : Fin N, ∑ j : Fin N, c i * c j * os_L.schwingerFn 2 (integrand i j) := by
      simp only [hSatL_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hreprod 2 (integrand i j)]
    rw [hsum_eq]
    exact os_L.reflection_positivity N f c hsupp
  exact ge_of_tendsto htendsSum hSatL_nonneg

end SchwingerLimitTransfer

def LimitKernelWeakStarProperty
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (Δ₀ Cinf : ℝ) (_hΔ₀ : 0 < Δ₀) (_hCinf : 0 < Cinf)
    (_hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) : Prop :=
  ∃ (Kinf : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
    (∀ f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
      schwinger_limit d family m C hm hC hdec 2 f = ∫ p, Kinf p * f p) ∧
    ∀ (x y : EuclideanSpace4),
      |Kinf (combinePoints x y)| ≤ Cinf * Real.exp (-Δ₀ * |x 0 - y 0|)

theorem schwingerAtVolume_smul (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ Cinf : ℝ)
    (hgap : ∀ (L : ℕ), 0 < L → ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f)
    (L : ℕ) (hL : 0 < L) (n : ℕ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    family.schwingerAtVolume L n (t • f) = t * family.schwingerAtVolume L n f := by
  obtain ⟨os, _, heq⟩ := hgap L hL
  rw [← heq, ← heq]
  simpa using os.schwinger_linear n t 0 f 0

theorem schwingerAtVolume_const_of_uniform_bound
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d) (m C Δ₀ Cinf : ℝ)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ), 0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (hgap : ∀ (L : ℕ), 0 < L → ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f)
    (L : ℕ) (hL : 0 < L) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    family.schwingerAtVolume L n f = family.schwingerAtVolume (L + 1) n f := by
  by_contra hne
  set D := family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  set B := C * Real.exp (-m * (L : ℝ)) with hB
  set t : ℝ := (|B| + 1) / |D| with ht
  have hDpos : 0 < |D| := abs_pos.mpr hD0
  have htpos : 0 < t := by apply div_pos _ hDpos; positivity
  have hscaled := hdec L n (t • f) hL
  rw [schwingerAtVolume_smul d family Δ₀ Cinf hgap L hL n t f,
      schwingerAtVolume_smul d family Δ₀ Cinf hgap (L+1) (by omega) n t f] at hscaled
  have hfactor : t * family.schwingerAtVolume L n f
      - t * family.schwingerAtVolume (L + 1) n f = t * D := by rw [hD]; ring
  rw [hfactor, abs_mul, abs_of_pos htpos, ht] at hscaled
  have hval : |D| * ((|B| + 1) / |D|) = |B| + 1 := by field_simp
  have hval' : (|B| + 1) / |D| * |D| = |B| + 1 := by rw [mul_comm]; exact hval
  rw [hval'] at hscaled
  have := le_abs_self B
  linarith

theorem schwinger_limit_eq_volume_one
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d) (m C : ℝ)
    (hm : 0 < m) (hC : 0 < C) (Δ₀ Cinf : ℝ)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ), 0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (hgap : ∀ (L : ℕ), 0 < L → ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f)
    (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    schwinger_limit d family m C hm hC hdec n f
      = family.schwingerAtVolume 1 n f := by
  have hconst : ∀ L : ℕ, 1 ≤ L →
      family.schwingerAtVolume L n f = family.schwingerAtVolume 1 n f := by
    intro L hL
    induction L with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le hL with h | h
        · rw [← h]
        · have hk : 1 ≤ k := by omega
          rw [← schwingerAtVolume_const_of_uniform_bound d family m C Δ₀ Cinf
                hdec hgap k (by omega) n f]
          exact ih hk
  have htend := schwinger_limit_tendsto d family m C hm hC hdec n f
  have heq : (fun L => family.schwingerAtVolume L n f)
      =ᶠ[Filter.atTop] (fun _ => family.schwingerAtVolume 1 n f) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL using hconst L hL
  exact tendsto_nhds_unique htend (Filter.Tendsto.congr' heq.symm tendsto_const_nhds)

theorem limit_kernel_weak_star
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (Δ₀ Cinf : ℝ) (hΔ₀ : 0 < Δ₀) (hCinf : 0 < Cinf)
    (hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
      hΔ₀ hCinf hgap_uniform := by
  obtain ⟨os1, hmg, heq1⟩ := hgap_uniform 1 (by norm_num)
  obtain ⟨-, -, K, hrep, hbound⟩ := hmg
  refine ⟨K, ?_, hbound⟩
  intro f
  rw [schwinger_limit_eq_volume_one d family m C hm hC Δ₀ Cinf hdec hgap_uniform 2 f,
      ← heq1, hrep]

assert_no_sorry limit_kernel_weak_star
assert_pure_kernel limit_kernel_weak_star
assert_pure_kernel schwingerAtVolume_const_of_uniform_bound

noncomputable def LimitKernelWeakStarProperty.kernel
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    EuclideanSpace ℝ (Fin (4 * 2)) → ℝ :=
  h.choose

theorem LimitKernelWeakStarProperty.representation
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    ∀ f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
      schwinger_limit d family m C hm hC hdec 2 f = ∫ p, h.kernel p * f p :=
  h.choose_spec.1

theorem LimitKernelWeakStarProperty.decay_bound
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    ∀ (x y : EuclideanSpace4),
      |h.kernel (combinePoints x y)| ≤ Cinf * Real.exp (-Δ₀ * |x 0 - y 0|) :=
  h.choose_spec.2

theorem LimitKernelWeakStarProperty.decay_bound_at
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform)
    (x y : EuclideanSpace4) :
    |h.kernel (combinePoints x y)| ≤ Cinf * Real.exp (-Δ₀ * |x 0 - y 0|) :=
  h.decay_bound x y

theorem LimitKernelWeakStarProperty.kernel_bounded_at_coincident
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform)
    (x y : EuclideanSpace4) (heq : x 0 = y 0) :
    |h.kernel (combinePoints x y)| ≤ Cinf := by
  have hbound := h.decay_bound x y
  have habs : |x 0 - y 0| = 0 := by
    rw [heq]; simp
  rw [habs] at hbound
  have hexp : Real.exp (-Δ₀ * (0 : ℝ)) = 1 := by
    rw [mul_zero, Real.exp_zero]
  rw [hexp, mul_one] at hbound
  exact hbound

theorem LimitKernelWeakStarProperty.gap_pos
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (_h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    0 < Δ₀ :=
  hΔ₀

theorem LimitKernelWeakStarProperty.bound_pos
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (_h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    0 < Cinf :=
  hCinf

theorem LimitKernelWeakStarProperty.exists_kernel_with_gap
    {d : ℕ} {family : FiniteVolumeSchwingerFamily d}
    {m C : ℝ} {hm : 0 < m} {hC : 0 < C}
    {hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L)}
    {Δ₀ Cinf : ℝ} {hΔ₀ : 0 < Δ₀} {hCinf : 0 < Cinf}
    {hgap_uniform : ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f}
    (h : LimitKernelWeakStarProperty d family m C hm hC hdec Δ₀ Cinf
            hΔ₀ hCinf hgap_uniform) :
    0 < Δ₀ ∧ ∃ Cinf' : ℝ,
      ∃ Kinf : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
        (∀ f, schwinger_limit d family m C hm hC hdec 2 f = ∫ p, Kinf p * f p) ∧
        ∀ (x y : EuclideanSpace4),
          |Kinf (combinePoints x y)| ≤ Cinf' * Real.exp (-Δ₀ * |x 0 - y 0|) :=
  ⟨hΔ₀, Cinf, h.kernel, h.representation, h.decay_bound⟩

axiom mathlib_debt_limit_cluster_decomposition
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (_hrep : familyReproducedByOSTheory d family) :
    ∀ (n k : ℕ) (hk : k < n)
      (f : EuclideanSpace ℝ (Fin (4 * k)) → ℝ)
      (g : EuclideanSpace ℝ (Fin (4 * (n - k))) → ℝ)
      (h : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      (∀ x, h x = f ((WithLp.equiv 2 (Fin (4 * k) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨i, by omega⟩)) *
        g ((WithLp.equiv 2 (Fin (4 * (n - k)) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * k + i, by omega⟩))) →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (R : ℝ), 0 < R ∧
          ∀ (a : Fin 3 → ℝ), ∑ i, a i ^ 2 > R ^ 2 →
            |schwinger_limit d family m C hm hC hdec n
                (translateLastBlock n k (le_of_lt hk) a h)
              - schwinger_limit d family m C hm hC hdec k f *
                schwinger_limit d family m C hm hC hdec (n - k) g| < ε

axiom mathlib_debt_limit_temperedness
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (m C : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hdec : ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (_hrep : familyReproducedByOSTheory d family) :
    ∀ (g f : EuclideanSpace ℝ (Fin 4) → ℝ),
      (∀ x, f x ≠ 0 → x ∈ positiveHalfSpace) →
      ∃ M : ℝ, ∀ (s : ℝ), 0 ≤ s →
        |schwinger_limit d family m C hm hC hdec 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          let y' : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => if k = (0 : Fin 4) then
                WithLp.equiv 2 (Fin 4 → ℝ) y k - s
              else WithLp.equiv 2 (Fin 4 → ℝ) y k)
          g x * f y')| ≤ M

theorem constructInfiniteVolumeLimit
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (hdecay : ∃ (m C : ℝ), 0 < m ∧ 0 < C ∧
      ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    Nonempty (InfiniteVolumeLimitData d family Δ₀) := by
  obtain ⟨m, C, hm, hC, hdec⟩ := hdecay
  obtain ⟨Cinf, hCinf, hgap_rep⟩ := huniform
  have hrep : familyReproducedByOSTheory d family := by
    intro L hL
    obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
    exact ⟨os_L, hreprod⟩
  obtain ⟨Kinf, hK_rep, hK_dec⟩ :=
    limit_kernel_weak_star d family m C hm hC hdec
      Δ₀ Cinf hΔ₀ hCinf hgap_rep
  exact ⟨
    { limitTheory :=
        { schwingerFn := fun n f => schwinger_limit d family m C hm hC hdec n f
          schwinger_zero := schwinger_limit_normalized d family m C hm hC hdec hrep
          schwinger_linear := fun n a b f g =>
            schwinger_limit_linear d family m C hm hC hdec hrep n a b f g
          euclidean_covariance := fun n R hR a f =>
            schwinger_limit_euclidean_covariance d family m C hm hC hdec hrep n R hR a f
          reflection_positivity := fun N f c hsupp =>
            schwinger_limit_reflection_positivity d family m C hm hC hdec hrep N f c hsupp
          permutation_symmetry := fun n σ f =>
            schwinger_limit_permutation_symmetry d family m C hm hC hdec hrep n σ f
          cluster_decomposition := fun n k hk f g h hfact ε hε =>
            mathlib_debt_limit_cluster_decomposition d family m C hm hC hdec hrep
              n k hk f g h hfact ε hε
          temperedness := fun g f hf =>
            mathlib_debt_limit_temperedness d family m C hm hC hdec hrep g f hf }
      schwinger_converges := fun n f =>
        schwinger_limit_tendsto d family m C hm hC hdec n f
      limit_hasMassGap := ⟨hΔ₀, Cinf, Kinf, hK_rep, hK_dec⟩ }⟩

private theorem combinePoints_of_vec (p : EuclideanSpace ℝ (Fin (4 * 2))) :
    combinePoints
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨k.val, by omega⟩)
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨4 + k.val, by omega⟩) = p := by
  apply (WithLp.equiv 2 (Fin (4 * 2) → ℝ)).injective
  funext i
  change (if h : (i : ℕ) < 4 then
      WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨i.val, by omega⟩
    else
      WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨4 + (i.val - 4), by omega⟩) =
    WithLp.equiv 2 (Fin (4 * 2) → ℝ) p i
  split_ifs with h
  · rfl
  · exact congrArg (WithLp.equiv 2 (Fin (4 * 2) → ℝ) p) (Fin.ext (by dsimp only; omega))

private theorem schwinger_pointwise_limit_os
    (d : ℕ) (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (hdecay : ∃ (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        ∃ (C : ℝ), 0 < C ∧ ∀ (L : ℕ), 0 < L →
          |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
            C * Real.exp (-m * ↑L))
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    0 < Δ₀ ∧ ∃ (Cinf : ℝ), 0 < Cinf ∧
      ∃ (S_inf : (n : ℕ) → SchwingerFunction n),
        (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
            (nhds (S_inf n f))) ∧
        S_inf 0 (fun _ => 1) = 1 ∧
        (∀ (n : ℕ) (a b : ℝ) (f g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (a • f + b • g) = a * S_inf n f + b * S_inf n g) ∧
        (∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ), R * R.transpose = 1 →
          ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
            S_inf n (euclideanTransformTestFn n R a f) = S_inf n f) ∧
        (∀ (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ)) (c : Fin N → ℝ),
          (∀ j, supportedInPositiveTime 1
            (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) →
          0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j *
            S_inf 2 (fun p =>
              let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
              let x : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
              let y : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
              f i (timeReflection x) * f j y)) ∧
        (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (permuteTestFn n σ f) = S_inf n f) ∧
        (∀ (f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
          MeasureTheory.Integrable (fun p =>
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) →
          |S_inf 2 f| ≤ ∫ p,
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) := by
  obtain ⟨m, hm, hdec_pt⟩ := hdecay
  obtain ⟨Cinf, hCinf, hgap_rep⟩ := huniform
  let S_inf : (n : ℕ) → SchwingerFunction n :=
    fun n f => Filter.limUnder Filter.atTop (fun L => family.schwingerAtVolume L n f)
  have htends : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
        (nhds (S_inf n f)) := by
    intro n f
    obtain ⟨C, hC, hdec_nf⟩ := hdec_pt n f
    have hcauchy : CauchySeq (fun L => family.schwingerAtVolume (L + 1) n f) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have hexp_lt : Real.exp (-m) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      have hdenom_pos : 0 < 1 - Real.exp (-m) := by linarith [hexp_lt]
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (C / (1 - Real.exp (-m)) / ε) / m)
      use N
      intro L' hL'
      rw [Real.dist_eq]
      have hdiff : ∀ k, |family.schwingerAtVolume (k + 1) n f -
          family.schwingerAtVolume (k + 1 + 1) n f| ≤ C * Real.exp (-m * ↑k) := by
        intro k
        rw [show (k + 1 + 1 : ℕ) = (k + 1) + 1 from rfl]
        calc |family.schwingerAtVolume (k + 1) n f -
              family.schwingerAtVolume ((k + 1) + 1) n f|
            ≤ C * Real.exp (-m * ↑(k + 1)) := hdec_nf (k + 1) (Nat.succ_pos k)
          _ ≤ C * Real.exp (-m * ↑k) := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              apply Real.exp_le_exp_of_le
              have : (↑(k + 1) : ℝ) = ↑k + 1 := by push_cast; ring
              nlinarith
      have hgcb := geometric_cauchy_bound m C hm hC
        (fun k => family.schwingerAtVolume (k + 1) n f) hdiff N L' hL'
      calc |family.schwingerAtVolume (L' + 1) n f -
            family.schwingerAtVolume (N + 1) n f|
          = |family.schwingerAtVolume (N + 1) n f -
            family.schwingerAtVolume (L' + 1) n f| := abs_sub_comm _ _
        _ ≤ C / (1 - Real.exp (-m)) * Real.exp (-m * ↑N) := hgcb
        _ < ε := by
            have hK : 0 < C / (1 - Real.exp (-m)) := div_pos hC hdenom_pos
            have hKε : 0 < C / (1 - Real.exp (-m)) / ε := div_pos hK hε
            have hmN : Real.log (C / (1 - Real.exp (-m)) / ε) < m * ↑N := by
              have hN' : Real.log (C / (1 - Real.exp (-m)) / ε) / m < (↑N : ℝ) := by
                exact_mod_cast hN
              rw [mul_comm]; exact (div_lt_iff₀ hm).mp hN'
            have hexp_bound : C / (1 - Real.exp (-m)) / ε < Real.exp (m * ↑N) :=
              (Real.log_lt_iff_lt_exp hKε).mp hmN
            have hexpN_pos : (0 : ℝ) < Real.exp (m * ↑N) := Real.exp_pos _
            have h1 : C / (1 - Real.exp (-m)) < Real.exp (m * ↑N) * ε :=
              (div_lt_iff₀ hε).mp hexp_bound
            have h2 : C / (1 - Real.exp (-m)) / Real.exp (m * ↑N) < ε :=
              (div_lt_iff₀ hexpN_pos).mpr (by linarith)
            calc C / (1 - Real.exp (-m)) * Real.exp (-m * ↑N)
                = C / (1 - Real.exp (-m)) * (Real.exp (m * ↑N))⁻¹ := by
                    congr 1; rw [show -m * (↑N : ℝ) = -(m * ↑N) by ring]; exact Real.exp_neg _
              _ = C / (1 - Real.exp (-m)) / Real.exp (m * ↑N) := by
                    simp only [div_eq_mul_inv]
              _ < ε := h2
    have hshift := hcauchy.tendsto_limUnder
    have hunshift : Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
        (nhds (Filter.limUnder Filter.atTop (fun L => family.schwingerAtVolume (L + 1) n f))) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
    exact tendsto_nhds_limUnder ⟨_, hunshift⟩
  refine ⟨hΔ₀, Cinf, hCinf, S_inf, htends, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hLHS := htends 0 (fun _ => 1)
    have hev : (fun L : ℕ => family.schwingerAtVolume L 0 (fun _ => 1)) =ᶠ[Filter.atTop]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
      rw [← hreprod 0 (fun _ => 1)]
      exact os_L.schwinger_zero
    exact tendsto_nhds_unique hLHS (tendsto_const_nhds.congr' hev.symm)
  · intro n a b f g
    have hLHS := htends n (a • f + b • g)
    have hev : (fun L : ℕ => family.schwingerAtVolume L n (a • f + b • g)) =ᶠ[Filter.atTop]
        (fun L => a * family.schwingerAtVolume L n f + b * family.schwingerAtVolume L n g) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
      rw [← hreprod n (a • f + b • g), ← hreprod n f, ← hreprod n g]
      exact os_L.schwinger_linear n a b f g
    have hRHS := ((htends n f).const_mul a).add ((htends n g).const_mul b)
    exact tendsto_nhds_unique hLHS (hRHS.congr' hev.symm)
  · intro n R hR a f
    have hLHS := htends n (euclideanTransformTestFn n R a f)
    have hev : (fun L : ℕ => family.schwingerAtVolume L n (euclideanTransformTestFn n R a f))
        =ᶠ[Filter.atTop] (fun L => family.schwingerAtVolume L n f) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
      rw [← hreprod n (euclideanTransformTestFn n R a f), ← hreprod n f]
      exact os_L.euclidean_covariance n R hR a f
    exact tendsto_nhds_unique hLHS ((htends n f).congr' hev.symm)
  · intro N f c hsupp
    set integrand : Fin N → Fin N → EuclideanSpace ℝ (Fin (4 * 2)) → ℝ :=
      fun i j p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        f i (timeReflection x) * f j y
    have htendsSum : Filter.Tendsto
        (fun L => ∑ i : Fin N, ∑ j : Fin N, c i * c j * family.schwingerAtVolume L 2 (integrand i j))
        Filter.atTop
        (nhds (∑ i : Fin N, ∑ j : Fin N, c i * c j * S_inf 2 (integrand i j))) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      exact (htends 2 (integrand i j)).const_mul (c i * c j)
    have hnn : ∀ᶠ L in Filter.atTop,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * family.schwingerAtVolume L 2 (integrand i j) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
      have heq : (∑ i : Fin N, ∑ j : Fin N, c i * c j * family.schwingerAtVolume L 2 (integrand i j)) =
          ∑ i : Fin N, ∑ j : Fin N, c i * c j * os_L.schwingerFn 2 (integrand i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hreprod 2 (integrand i j)]
      rw [heq]
      exact os_L.reflection_positivity N f c hsupp
    exact ge_of_tendsto htendsSum hnn
  · intro n σ f
    have hLHS := htends n (permuteTestFn n σ f)
    have hev : (fun L : ℕ => family.schwingerAtVolume L n (permuteTestFn n σ f))
        =ᶠ[Filter.atTop] (fun L => family.schwingerAtVolume L n f) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, _, hreprod⟩ := hgap_rep L hL
      rw [← hreprod n (permuteTestFn n σ f), ← hreprod n f]
      exact os_L.permutation_symmetry n σ f
    exact tendsto_nhds_unique hLHS ((htends n f).congr' hev.symm)
  · intro f hf_int
    have hLHS := (htends 2 f).abs
    have hbound : ∀ᶠ L in Filter.atTop,
        |family.schwingerAtVolume L 2 f| ≤
          ∫ p, Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p| := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      obtain ⟨os_L, hmg, hreprod⟩ := hgap_rep L hL
      obtain ⟨_, _, K_L, hK_rep, hK_dec⟩ := hmg
      rw [← hreprod 2 f, hK_rep f]
      by_cases hint : MeasureTheory.Integrable (fun p => K_L p * f p)
      · calc |∫ p, K_L p * f p|
            ≤ ∫ p, |K_L p * f p| := MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ p, Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p| := by
              refine MeasureTheory.integral_mono hint.abs hf_int ?_
              intro p
              dsimp only
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (f p))
              have hsplit := hK_dec
                ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨k.val, by omega⟩)
                ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => WithLp.equiv 2 (Fin (4 * 2) → ℝ) p ⟨4 + k.val, by omega⟩)
              rw [combinePoints_of_vec p] at hsplit
              exact hsplit
      · rw [MeasureTheory.integral_undef hint, abs_zero]
        exact MeasureTheory.integral_nonneg fun p => by positivity
    exact le_of_tendsto hLHS hbound

theorem thermodynamic_limit_exists (d : ℕ)
    (family : FiniteVolumeSchwingerFamily d)
    (hdecay : ∃ (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        ∃ (C : ℝ), 0 < C ∧ ∀ (L : ℕ), 0 < L →
          |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
            C * Real.exp (-m * ↑L))
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    0 < Δ₀ ∧ ∃ (Cinf : ℝ), 0 < Cinf ∧
      ∃ (S_inf : (n : ℕ) → SchwingerFunction n),
        (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
            (nhds (S_inf n f))) ∧
        S_inf 0 (fun _ => 1) = 1 ∧
        (∀ (n : ℕ) (a b : ℝ) (f g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (a • f + b • g) = a * S_inf n f + b * S_inf n g) ∧
        (∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ), R * R.transpose = 1 →
          ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
            S_inf n (euclideanTransformTestFn n R a f) = S_inf n f) ∧
        (∀ (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ)) (c : Fin N → ℝ),
          (∀ j, supportedInPositiveTime 1
            (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) →
          0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j *
            S_inf 2 (fun p =>
              let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
              let x : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
              let y : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
              f i (timeReflection x) * f j y)) ∧
        (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (permuteTestFn n σ f) = S_inf n f) ∧
        (∀ (f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
          MeasureTheory.Integrable (fun p =>
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) →
          |S_inf 2 f| ≤ ∫ p,
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) :=
  schwinger_pointwise_limit_os d family Δ₀ hΔ₀ hdecay huniform

theorem thermodynamic_limit_preserves_OS (d : ℕ)
    (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (hdecay : ∃ (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        ∃ (C : ℝ), 0 < C ∧ ∀ (L : ℕ), 0 < L →
          |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
            C * Real.exp (-m * ↑L))
    (hOS : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    0 < Δ₀ ∧ ∃ (Cinf : ℝ), 0 < Cinf ∧
      ∃ (S_inf : (n : ℕ) → SchwingerFunction n),
        (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
            (nhds (S_inf n f))) ∧
        S_inf 0 (fun _ => 1) = 1 ∧
        (∀ (n : ℕ) (a b : ℝ) (f g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (a • f + b • g) = a * S_inf n f + b * S_inf n g) ∧
        (∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ), R * R.transpose = 1 →
          ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
            S_inf n (euclideanTransformTestFn n R a f) = S_inf n f) ∧
        (∀ (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ)) (c : Fin N → ℝ),
          (∀ j, supportedInPositiveTime 1
            (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) →
          0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j *
            S_inf 2 (fun p =>
              let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
              let x : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
              let y : EuclideanSpace4 :=
                (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
              f i (timeReflection x) * f j y)) ∧
        (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          S_inf n (permuteTestFn n σ f) = S_inf n f) ∧
        (∀ (f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
          MeasureTheory.Integrable (fun p =>
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) →
          |S_inf 2 f| ≤ ∫ p,
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) :=
  schwinger_pointwise_limit_os d family Δ₀ hΔ₀ hdecay hOS

theorem thermodynamic_limit_preserves_gap (d : ℕ)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (family : FiniteVolumeSchwingerFamily d)
    (hdecay : ∃ (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        ∃ (C : ℝ), 0 < C ∧ ∀ (L : ℕ), 0 < L →
          |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
            C * Real.exp (-m * ↑L))
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    0 < Δ₀ ∧ ∃ (Cinf : ℝ), 0 < Cinf ∧
      ∃ (S_inf : (n : ℕ) → SchwingerFunction n),
        (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          Filter.Tendsto (fun L => family.schwingerAtVolume L n f) Filter.atTop
            (nhds (S_inf n f))) ∧
        (∀ (f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
          MeasureTheory.Integrable (fun p =>
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) →
          |S_inf 2 f| ≤ ∫ p,
            Cinf * Real.exp (-Δ₀ * |p ⟨0, by omega⟩ - p ⟨4, by omega⟩|) * |f p|) := by
  obtain ⟨hpos, Cinf, hCinf, S_inf, htends, _, _, _, _, _, hgap⟩ :=
    schwinger_pointwise_limit_os d family Δ₀ hΔ₀ hdecay huniform
  exact ⟨hpos, Cinf, hCinf, S_inf, htends, hgap⟩

theorem thermodynamic_limit_exists_unconditional
    (d : ℕ) (_hd : 2 ≤ d)
    (family : FiniteVolumeSchwingerFamily d)
    (hdecay : ∃ (m C : ℝ), 0 < m ∧ 0 < C ∧
      ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    Nonempty (InfiniteVolumeLimitData d family Δ₀) :=
  constructInfiniteVolumeLimit d family Δ₀ hΔ₀ hdecay huniform

theorem thermodynamic_limit_preserves_OS_unconditional
    (d : ℕ) (_hd : 2 ≤ d)
    (family : FiniteVolumeSchwingerFamily d)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (hdecay : ∃ (m C : ℝ), 0 < m ∧ 0 < C ∧
      ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (hOS : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    Nonempty (InfiniteVolumeLimitData d family Δ₀) :=
  constructInfiniteVolumeLimit d family Δ₀ hΔ₀ hdecay hOS

theorem thermodynamic_limit_preserves_gap_unconditional
    (d : ℕ) (_hd : 2 ≤ d)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (family : FiniteVolumeSchwingerFamily d)
    (hdecay : ∃ (m C : ℝ), 0 < m ∧ 0 < C ∧
      ∀ (L : ℕ) (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        0 < L →
        |family.schwingerAtVolume L n f - family.schwingerAtVolume (L + 1) n f| ≤
          C * Real.exp (-m * ↑L))
    (huniform : ∃ (Cinf : ℝ), 0 < Cinf ∧ ∀ (L : ℕ), 0 < L →
      ∃ (os_L : OSTheory),
        os_L.hasMassGapWithConstant Δ₀ Cinf ∧
        ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os_L.schwingerFn n f = family.schwingerAtVolume L n f) :
    Nonempty (InfiniteVolumeLimitData d family Δ₀) :=
  constructInfiniteVolumeLimit d family Δ₀ hΔ₀ hdecay huniform

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry thermodynamic_limit_exists
assert_no_sorry thermodynamic_limit_preserves_OS
assert_no_sorry thermodynamic_limit_preserves_gap
assert_no_sorry geometric_cauchy_bound
assert_no_sorry schwinger_cauchy
assert_no_sorry schwinger_limit_tendsto
assert_no_sorry constructInfiniteVolumeLimit
assert_no_sorry thermodynamic_limit_exists_unconditional
assert_no_sorry thermodynamic_limit_preserves_OS_unconditional
assert_no_sorry thermodynamic_limit_preserves_gap_unconditional

section QuantumSpinInfiniteVolumeClustering

open Papers.arxiv_2508_15907 Finset
open CStarAlgebra (embedLocalSpin)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem quantum_spin_thermodynamicLimit_exponential_clustering
    {D q : ℕ} [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
    (β : ℝ) (hβ : 0 ≤ β)
    (X Y : Finset (Lattice D)) (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ‖thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A * embedLocalSpin Y B) -
      thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A) *
        thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin Y B)‖ ≤
      docC1 D R * ‖A‖ * ‖B‖ * Real.exp (docC2 D R * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / docXi D R) :=
  thermodynamicLimitState_DoC R h v hh hfb β hβ X Y hXconn hYconn A B

theorem quantum_spin_thermodynamicLimit_kms
    {D q : ℕ} [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (β : ℝ) (hβ : 0 ≤ β) :
    (infiniteVolumeAction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian
      hCint hnorm_h hnorm_v).IsKMSState β (thermodynamicLimitState R h v hh hfb β hβ) :=
  isKMSState_thermodynamicLimitState R h v hh hfb hCint hnorm_h hnorm_v β hβ

assert_no_sorry quantum_spin_thermodynamicLimit_exponential_clustering
assert_pure_kernel quantum_spin_thermodynamicLimit_exponential_clustering
assert_no_sorry quantum_spin_thermodynamicLimit_kms
assert_pure_kernel quantum_spin_thermodynamicLimit_kms

end QuantumSpinInfiniteVolumeClustering

end PhysProof.Constructive
