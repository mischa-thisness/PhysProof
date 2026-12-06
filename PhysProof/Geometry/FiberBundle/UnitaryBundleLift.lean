import PhysProof.Geometry.FiberBundle.CrossChartLift
import PhysProof.Geometry.FiberBundle.MatrixHorizontalLift
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Unitary Bundle Lift (non-abelian, U(n)) — The first NON-ABELIAN bundle-grade horizontal lift — a locally trivial principal U(n)-bundle. -/

open Set
open scoped NNReal

namespace PhysProof
namespace UnitaryBundleLift

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

theorem matrixLift_mem_unitary_Icc
    (A : ℝ → 𝔸) {lo hi : ℝ} (g : ℝ → 𝔸) (C : ℝ≥0)
    (hC : ∀ t ∈ Icc lo hi, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Icc lo hi, star (A t) = -(A t))
    (hg : ∀ t ∈ Icc lo hi, HasDerivWithinAt g (-(A t * g t)) (Icc lo hi) t)
    (h0 : g lo ∈ unitary 𝔸) :
    ∀ s ∈ Icc lo hi, g s ∈ unitary 𝔸 := by
  set T : ℝ := hi - lo with hT
  have hcont : ContinuousOn g (Icc lo hi) := HasDerivWithinAt.continuousOn hg
  have hshift : ∀ u ∈ Icc (0 : ℝ) T, u + lo ∈ Icc lo hi := by
    intro u hu; constructor <;> linarith [hu.1, hu.2]
  have hshift' : ∀ u ∈ Ico (0 : ℝ) T, u + lo ∈ Ico lo hi := by
    intro u hu; constructor <;> linarith [hu.1, hu.2]
  have key := MatrixHorizontalLift.matrixLift_mem_unitary (fun u => A (u + lo)) T
    (fun u => g (u + lo)) C
    (fun u hu => hC _ (Ico_subset_Icc_self (hshift' u hu)))
    (fun u hu => hanti _ (Ico_subset_Icc_self (hshift' u hu)))
    (hcont.comp (continuous_add_const lo).continuousOn hshift)
    (fun u hu => by
      have h1 : HasDerivWithinAt g (-(A (u + lo) * g (u + lo))) (Ici (u + lo)) (u + lo) :=
        (hg _ (Ico_subset_Icc_self (hshift' u hu))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem (hshift' u hu))
      have h2 : HasDerivWithinAt (fun v : ℝ => v + lo) (1 : ℝ) (Ici u) u :=
        ((hasDerivAt_id u).add_const lo).hasDerivWithinAt
      have h3 := h1.scomp u h2 (fun v hv => by
        simp only [mem_Ici] at hv ⊢; linarith)
      simp only [Function.comp_def, one_smul] at h3
      convert h3 using 1 <;> rfl)
    (by simpa using h0)
  intro s hs
  have hu : s - lo ∈ Icc (0 : ℝ) T := by constructor <;> linarith [hs.1, hs.2]
  simpa using key (s - lo) hu

def SolOdeUnitary {ι : Type*} (A : ι → ℝ → 𝔸) (i : ι) (lo hi : ℝ)
    (c : ℝ → unitary 𝔸) : Prop :=
  ∀ t ∈ Icc lo hi,
    HasDerivWithinAt (fun s => ((c s : unitary 𝔸) : 𝔸)) (-(A i t * (c t : 𝔸))) (Icc lo hi) t

theorem exists_solOdeUnitary {ι : Type*}
    (A : ι → ℝ → 𝔸) (Mb : ι → ℝ≥0)
    (hA : ∀ i t, ‖A i t‖₊ ≤ Mb i)
    (hcont : ∀ i, Continuous (A i))
    (hanti : ∀ i t, star (A i t) = -(A i t))
    (i : ι) (lo hi : ℝ) (a : unitary 𝔸) :
    ∃ c : ℝ → unitary 𝔸, c lo = a ∧ SolOdeUnitary A i lo hi c := by
  classical
  by_cases hab : lo ≤ hi
  ·
    have hA' : ∀ t ∈ Icc lo hi, ‖ContinuousLinearMap.mul ℝ 𝔸 (A i t)‖ ≤ ((Mb i : ℝ)) :=
      fun t _ => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 (A i t)).trans
        (by exact_mod_cast hA i t)
    have hcont' : ∀ x : 𝔸,
        ContinuousOn (fun t => -(ContinuousLinearMap.mul ℝ 𝔸 (A i t) x)) (Icc lo hi) := by
      intro x
      simp only [ContinuousLinearMap.mul_apply']
      exact (((hcont i).mul continuous_const).neg).continuousOn
    obtain ⟨g, hg0, hgd⟩ := exists_horizontalLift_Icc_of_linear (E := 𝔸)
      (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (A i t)) hab (Mb i) hA' hcont' (a : 𝔸)
    have hgd' : ∀ t ∈ Icc lo hi, HasDerivWithinAt g (-(A i t * g t)) (Icc lo hi) t :=
      fun t ht => by simpa [ContinuousLinearMap.mul_apply'] using hgd t ht
    have hmem : ∀ s ∈ Icc lo hi, g s ∈ unitary 𝔸 :=
      matrixLift_mem_unitary_Icc (A i) g (Mb i) (fun t _ => hA i t) (fun t _ => hanti i t)
        hgd' (by rw [hg0]; exact a.2)
    refine ⟨fun s => if h : g s ∈ unitary 𝔸 then ⟨g s, h⟩ else a, ?_, ?_⟩
    · have hlo : g lo ∈ unitary 𝔸 := by rw [hg0]; exact a.2
      simp only [hlo, dite_true]
      exact Subtype.ext hg0
    · intro t ht
      have hcoe : ∀ s ∈ Icc lo hi,
          (((fun s => if h : g s ∈ unitary 𝔸 then (⟨g s, h⟩ : unitary 𝔸) else a) s
            : unitary 𝔸) : 𝔸) = g s := by
        intro s hs; simp [hmem s hs]
      have h := (hgd' t ht).congr_of_mem hcoe ht
      rw [hcoe t ht]
      exact h
  · refine ⟨fun _ => a, rfl, ?_⟩
    intro t ht
    exact absurd (le_trans ht.1 ht.2) hab

omit [CompleteSpace 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem solOdeUnitary_unique_on_window {ι : Type*}
    (A : ι → ℝ → 𝔸) (Mb : ι → ℝ≥0)
    (hA : ∀ i t, ‖A i t‖₊ ≤ Mb i)
    (i : ι) {lo hi : ℝ} {c₁ c₂ : ℝ → unitary 𝔸}
    (h₁ : SolOdeUnitary A i lo hi c₁) (h₂ : SolOdeUnitary A i lo hi c₂)
    (h0 : c₁ lo = c₂ lo) :
    ∀ s ∈ Icc lo hi, c₁ s = c₂ s := by
  have hA' : ∀ t ∈ Ico lo hi, ‖ContinuousLinearMap.mul ℝ 𝔸 (A i t)‖ ≤ ((Mb i : ℝ)) :=
    fun t _ => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 (A i t)).trans
      (by exact_mod_cast hA i t)
  have heq : EqOn (fun s => ((c₁ s : unitary 𝔸) : 𝔸)) (fun s => ((c₂ s : unitary 𝔸) : 𝔸))
      (Icc lo hi) :=
    horizontalLift_Icc_unique_of_linear (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (A i t))
      (Mb i) hA'
      (fun t ht => by simpa [ContinuousLinearMap.mul_apply'] using h₁ t ht)
      (fun t ht => by simpa [ContinuousLinearMap.mul_apply'] using h₂ t ht)
      (by simp [h0])
  intro s hs
  exact Subtype.ext (heq hs)

section Bundle

variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (unitary 𝔸) P]

theorem exists_bundle_horizontalLift_unitary
    (LTB : LocallyTrivialPrincipalBundle (unitary 𝔸) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → 𝔸) (Mb : ι → ℝ≥0)
    (hA : ∀ i t, ‖A i t‖₊ ≤ Mb i)
    (hcont : ∀ i, Continuous (A i))
    (hanti : ∀ i t, star (A i t) = -(A i t))
    (c₀ : unitary 𝔸) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → unitary 𝔸) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      c 0 (t 0) = c₀ ∧
      (∀ n, SolOdeUnitary A (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) :=
  LTB.exists_crossChart_pointCurve hγ (SolOdeUnitary A) c₀
    (exists_solOdeUnitary A Mb hA hcont hanti)

theorem exists_bundle_horizontalLift_unitary_from
    (LTB : LocallyTrivialPrincipalBundle (unitary 𝔸) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → 𝔸) (Mb : ι → ℝ≥0)
    (hA : ∀ i t, ‖A i t‖₊ ≤ Mb i)
    (hcont : ∀ i, Continuous (A i))
    (hanti : ∀ i t, star (A i t) = -(A i t))
    (p₀ : P) (hp₀ : LTB.proj p₀ = γ 0) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → unitary 𝔸) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      p 0 = p₀ ∧
      (∀ n, ∀ s ∈ Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
      (∀ n, SolOdeUnitary A (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) :=
  LTB.exists_crossChart_pointCurve_from hγ (SolOdeUnitary A) p₀ hp₀
    (exists_solOdeUnitary A Mb hA hcont hanti)

end Bundle

example : ∃ c : ℝ → unitary ℂ, c 0 = 1 ∧
    SolOdeUnitary (ι := Unit) (fun _ _ => Complex.I) () 0 1 c :=
  exists_solOdeUnitary (ι := Unit) (fun _ _ => Complex.I) (fun _ => 1)
    (fun _ _ => by simp) (fun _ => continuous_const)
    (fun _ _ => by simp) () 0 1 1

example (c : ℝ → unitary ℂ) (hc0 : c 0 = 1)
    (hc : SolOdeUnitary (ι := Unit) (fun _ _ => Complex.I) () 0 1 c)
    (c' : ℝ → unitary ℂ) (hc'0 : c' 0 = 1)
    (hc' : SolOdeUnitary (ι := Unit) (fun _ _ => Complex.I) () 0 1 c') :
    ∀ s ∈ Icc (0 : ℝ) 1, c s = c' s :=
  solOdeUnitary_unique_on_window (ι := Unit) (fun _ _ => Complex.I) (fun _ => 1)
    (fun _ _ => by simp) () hc hc' (by rw [hc0, hc'0])

section TransportSet

open MatrixHorizontalLift in
def IsRestTransport (u : 𝔸) : Prop :=
  ∃ (T ε : ℝ) (C : ℝ≥0) (A : ℝ → 𝔸) (g : ℝ → 𝔸),
    0 < T ∧ 0 < ε ∧
    (∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C) ∧
    (∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t) ∧
    RestsAtEnds A T ε ∧
    g 0 = 1 ∧ g T = u ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t

theorem restTransport_mem_unitary {u : 𝔸} (hu : IsRestTransport u) :
    u ∈ unitary 𝔸 := by
  obtain ⟨T, ε, C, A, g, hT, hε, hC, hanti, hrest, hg0, hgT, hg⟩ := hu
  have h0 : g 0 ∈ unitary 𝔸 := by rw [hg0]; exact one_mem _
  have key := matrixLift_mem_unitary_Icc A g C hC hanti hg h0
  rw [← hgT]
  exact key T ⟨hT.le, le_rfl⟩

omit [CompleteSpace 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
open MatrixHorizontalLift in
theorem one_mem_restTransport : IsRestTransport (1 : 𝔸) := by
  refine ⟨1, 1, 0, fun _ => 0, fun _ => 1, one_pos, one_pos, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro t _; simp
  · intro t _; simp
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro t _
    simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : 𝔸)

open MatrixHorizontalLift in
theorem star_mem_restTransport {u : 𝔸} (hu : IsRestTransport u) :
    IsRestTransport (star u) := by
  have huU : u ∈ unitary 𝔸 := restTransport_mem_unitary hu
  obtain ⟨T, ε, C, A, g, hT, hε, hC, hanti, hrest, hg0, hgT, hg⟩ := hu
  refine ⟨T, ε, C, fun σ => -A (T - σ), fun σ => g (T - σ) * star u,
    hT, hε, ?_, ?_, restsAtEnds_reverse A T ε hrest, ?_, ?_, ?_⟩
  ·
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    have hmem : T - t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
    show ‖-A (T - t)‖₊ ≤ C
    rw [nnnorm_neg]
    exact hC (T - t) hmem
  ·
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    have hmem : T - t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
    show star (-A (T - t)) = -(-A (T - t))
    rw [star_neg, hanti (T - t) hmem]
  ·
    show g (T - 0) * star u = 1
    rw [sub_zero, hgT]
    exact (Unitary.mem_iff.mp huU).2
  ·
    show g (T - T) * star u = star u
    rw [sub_self, hg0, one_mul]
  ·
    intro s hs
    have h := (matrixLift_reverse A T g hg s hs).mul_const (star u)
    have heq : -(-A (T - s) * g (T - s)) * star u
        = -(-A (T - s) * (g (T - s) * star u)) := by noncomm_ring
    rw [heq] at h
    exact h

omit [CompleteSpace 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
open MatrixHorizontalLift in
theorem mul_mem_restTransport {u v : 𝔸}
    (hu : IsRestTransport u) (hv : IsRestTransport v) :
    IsRestTransport (v * u) := by
  obtain ⟨T₁, ε₁, C₁, A₁, g₁, hT₁, hε₁, hC₁, hanti₁, hrest₁, hg₁0, hg₁T, hg₁⟩ := hu
  obtain ⟨T₂, ε₂, C₂, A₂, g₂, hT₂, hε₂, hC₂, hanti₂, hrest₂, hg₂0, hg₂T, hg₂⟩ := hv
  have hseam : A₁ T₁ = A₂ 0 := by
    rw [hrest₁.2 T₁ (by linarith) le_rfl, hrest₂.1 0 le_rfl hε₂]
  refine ⟨T₁ + T₂, min ε₁ ε₂, max C₁ C₂, concatCoeff A₁ A₂ T₁,
    concatLift g₁ g₂ T₁, by linarith, lt_min hε₁ hε₂, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    by_cases hlt : t < T₁
    · have : concatCoeff A₁ A₂ T₁ t = A₁ t := by simp [concatCoeff, hlt]
      rw [this]
      exact le_trans (hC₁ t ⟨ht0, hlt.le⟩) (le_max_left _ _)
    · have : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by simp [concatCoeff, hlt]
      rw [this]
      replace hlt : T₁ ≤ t := not_lt.mp hlt
      exact le_trans (hC₂ (t - T₁) ⟨by linarith, by linarith⟩) (le_max_right _ _)
  ·
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    by_cases hlt : t < T₁
    · have h : concatCoeff A₁ A₂ T₁ t = A₁ t := by simp [concatCoeff, hlt]
      rw [h]
      exact hanti₁ t ⟨ht0, hlt.le⟩
    · have h : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by simp [concatCoeff, hlt]
      rw [h]
      replace hlt : T₁ ≤ t := not_lt.mp hlt
      exact hanti₂ (t - T₁) ⟨by linarith, by linarith⟩
  ·
    intro t ht0 htε
    by_cases hlt : t < T₁
    · have h : concatCoeff A₁ A₂ T₁ t = A₁ t := by simp [concatCoeff, hlt]
      rw [h]
      exact hrest₁.1 t ht0 (lt_of_lt_of_le htε (min_le_left _ _))
    · have h : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by simp [concatCoeff, hlt]
      rw [h]
      replace hlt : T₁ ≤ t := not_lt.mp hlt
      have hε₂' : t - T₁ < ε₂ := by
        have := lt_of_lt_of_le htε (min_le_right ε₁ ε₂)
        linarith
      exact hrest₂.1 (t - T₁) (by linarith) hε₂'
  ·
    intro t htlo hthi
    by_cases hlt : t < T₁
    · have h : concatCoeff A₁ A₂ T₁ t = A₁ t := by simp [concatCoeff, hlt]
      rw [h]
      have hεle : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
      exact hrest₁.2 t (by linarith) hlt.le
    · have h : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by simp [concatCoeff, hlt]
      rw [h]
      replace hlt : T₁ ≤ t := not_lt.mp hlt
      have hεle : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
      exact hrest₂.2 (t - T₁) (by linarith) (by linarith)
  ·
    rw [concatLift_zero g₁ g₂ T₁ hT₁.le, hg₁0]
  ·
    rw [concatLift_end g₁ g₂ T₁ T₂ hT₂, hg₂T, hg₁T]
  ·
    exact matrixLift_concat_Icc A₁ A₂ T₁ T₂ hT₁.le hT₂.le g₁ g₂ hg₂0 hseam hg₁ hg₂

example {u v : 𝔸} (hu : IsRestTransport u) (hv : IsRestTransport v) :
    IsRestTransport (star (v * u)) :=
  star_mem_restTransport (mul_mem_restTransport hu hv)

example {u v : 𝔸} (hu : IsRestTransport u) (hv : IsRestTransport v) :
    v * u ∈ unitary 𝔸 :=
  restTransport_mem_unitary (mul_mem_restTransport hu hv)

end TransportSet

section SubgroupPackaging

open MatrixHorizontalLift in
def restTransportSubgroup : Subgroup (unitary 𝔸) where
  carrier := {u : unitary 𝔸 | IsRestTransport (u : 𝔸)}
  one_mem' := by
    show IsRestTransport ((1 : unitary 𝔸) : 𝔸)
    simpa using (one_mem_restTransport : IsRestTransport (1 : 𝔸))
  mul_mem' := by
    intro a b ha hb
    show IsRestTransport ((a * b : unitary 𝔸) : 𝔸)
    simpa using mul_mem_restTransport (u := (b : 𝔸)) (v := (a : 𝔸)) hb ha
  inv_mem' := by
    intro a ha
    show IsRestTransport ((a⁻¹ : unitary 𝔸) : 𝔸)
    rw [← Unitary.star_eq_inv]
    simpa using star_mem_restTransport ha

@[simp] theorem mem_restTransportSubgroup {u : unitary 𝔸} :
    u ∈ restTransportSubgroup ↔ IsRestTransport (u : 𝔸) := Iff.rfl

theorem mem_restTransportSubgroup_iff_of_mem_unitary {u : 𝔸} (hu : u ∈ unitary 𝔸) :
    (⟨u, hu⟩ : unitary 𝔸) ∈ restTransportSubgroup ↔ IsRestTransport u := Iff.rfl

theorem restTransport_mem_subgroup {u : 𝔸} (hu : IsRestTransport u) :
    (⟨u, restTransport_mem_unitary hu⟩ : unitary 𝔸) ∈ restTransportSubgroup := hu

example {a b : unitary 𝔸} (ha : a ∈ restTransportSubgroup)
    (hb : b ∈ restTransportSubgroup) :
    a * b⁻¹ ∈ restTransportSubgroup :=
  mul_mem ha (inv_mem hb)

example (S : Set (unitary 𝔸))
    (hS : ∀ x ∈ S, x ∈ (restTransportSubgroup : Subgroup (unitary 𝔸))) :
    Subgroup.closure S ≤ restTransportSubgroup :=
  (Subgroup.closure_le _).mpr hS

end SubgroupPackaging

section RestIsFree

def IsTransport (u : 𝔸) : Prop :=
  ∃ (T : ℝ) (C : ℝ≥0) (A : ℝ → 𝔸) (g : ℝ → 𝔸),
    0 < T ∧
    (∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C) ∧
    (∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t) ∧
    g 0 = 1 ∧ g T = u ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t

theorem isTransport_endpoint {T : ℝ} {C : ℝ≥0} {A g : ℝ → 𝔸} (hT : 0 < T)
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    IsTransport (g T) :=
  ⟨T, C, A, g, hT, hC, hanti, hg0, rfl, hg⟩

theorem isTransport_of_isRestTransport {u : 𝔸} (hu : IsRestTransport u) :
    IsTransport u := by
  obtain ⟨T, _, C, A, g, hT, _, hC, hanti, _, hg0, hgT, hg⟩ := hu
  exact ⟨T, C, A, g, hT, hC, hanti, hg0, hgT, hg⟩

open MatrixHorizontalLift in
theorem isRestTransport_of_isTransport {u : 𝔸} (hu : IsTransport u) :
    IsRestTransport u := by
  obtain ⟨T, C, A, g, hT, hC, hanti, hg0, hgT, hg⟩ := hu
  have hε : (0 : ℝ) < T / 4 := by linarith
  have hTε : 2 * (T / 4) < T := by linarith
  obtain ⟨φ, dφ, D, h0, hTT, hmaps, hφ, hdφ, hDb⟩ :=
    exists_restSchedule_bounded hε hTε
  refine ⟨T, T / 4, D * C, fun t => dφ t • A (φ t), g ∘ φ,
    hT, hε, ?_, ?_, reparam_mem_restingCoeffs A φ dφ T (T / 4) hdφ,
    ?_, ?_, matrixLift_reparam A g φ dφ T hmaps hφ hg⟩
  · intro t ht
    show ‖dφ t • A (φ t)‖₊ ≤ D * C
    calc ‖dφ t • A (φ t)‖₊ ≤ ‖dφ t‖₊ * ‖A (φ t)‖₊ := nnnorm_smul_le _ _
      _ ≤ D * C := mul_le_mul' (hDb t ht) (hC _ (hmaps ht))
  · intro t ht
    show star (dφ t • A (φ t)) = -(dφ t • A (φ t))
    rw [star_smul, star_trivial, hanti _ (hmaps ht), smul_neg]
  · show g (φ 0) = 1
    rw [h0, hg0]
  · show g (φ T) = u
    rw [hTT, hgT]

theorem isRestTransport_iff_isTransport {u : 𝔸} :
    IsRestTransport u ↔ IsTransport u :=
  ⟨isTransport_of_isRestTransport, isRestTransport_of_isTransport⟩

@[simp] theorem mem_restTransportSubgroup_iff_isTransport {u : unitary 𝔸} :
    u ∈ restTransportSubgroup ↔ IsTransport (u : 𝔸) :=
  isRestTransport_iff_isTransport

theorem transport_mem_restTransportSubgroup {T : ℝ} {C : ℝ≥0} {A g : ℝ → 𝔸}
    (hT : 0 < T)
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    (⟨g T, restTransport_mem_unitary (isRestTransport_of_isTransport
        (isTransport_endpoint hT hC hanti hg0 hg))⟩ : unitary 𝔸)
      ∈ restTransportSubgroup :=
  isRestTransport_of_isTransport (isTransport_endpoint hT hC hanti hg0 hg)

theorem isTransport_exp {a : 𝔸} (ha : star a = -a) :
    IsTransport (NormedSpace.exp a) := by
  have hgT : (fun t : ℝ => NormedSpace.exp (t • a)) 1 = NormedSpace.exp a := by
    simp
  rw [← hgT]
  refine isTransport_endpoint (C := ‖a‖₊) (A := fun _ : ℝ => -a)
    (g := fun t : ℝ => NormedSpace.exp (t • a))
    one_pos (fun t _ => ?_) (fun t _ => ?_) ?_ (fun t _ => ?_)
  · show ‖-a‖₊ ≤ ‖a‖₊
    rw [nnnorm_neg]
  · show star (-a) = -(-a)
    rw [star_neg, ha, neg_neg]
  · show NormedSpace.exp ((0 : ℝ) • a) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t
    refine (h.congr_deriv ?_).hasDerivWithinAt
    show a * NormedSpace.exp (t • a) = -(-a * NormedSpace.exp (t • a))
    rw [neg_mul, neg_neg]

theorem exp_mem_restTransportSubgroup {a : 𝔸} (ha : star a = -a) :
    (⟨NormedSpace.exp a,
      restTransport_mem_unitary
        (isRestTransport_of_isTransport (isTransport_exp ha))⟩ : unitary 𝔸)
      ∈ restTransportSubgroup :=
  isRestTransport_of_isTransport (isTransport_exp ha)

theorem constI_not_restsAtEnds {T ε : ℝ} (hε : 0 < ε) :
    ¬ MatrixHorizontalLift.RestsAtEnds (fun _ : ℝ => Complex.I) T ε := by
  rintro ⟨hlo, -⟩
  exact Complex.I_ne_zero (hlo 0 le_rfl hε)

theorem isTransport_exp_neg_I :
    IsTransport (Complex.exp (-Complex.I)) := by
  have hgT : (fun t : ℝ => Complex.exp (-Complex.I * t)) 1
      = Complex.exp (-Complex.I) := by norm_num
  rw [← hgT]
  refine isTransport_endpoint (C := 1) (A := fun _ : ℝ => Complex.I)
    (g := fun t : ℝ => Complex.exp (-Complex.I * t))
    one_pos (fun t _ => ?_) (fun t _ => ?_) ?_ (fun t _ => ?_)
  · simp
  · simp
  · show Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 1
    norm_num
  · have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ))
        (-Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
    have := hlin.cexp
    refine (this.congr_deriv ?_).hasDerivWithinAt
    show Complex.exp (-Complex.I * t) * (-Complex.I * 1)
      = -(Complex.I * Complex.exp (-Complex.I * t))
    ring

theorem exp_neg_I_ne_one : Complex.exp (-Complex.I) ≠ 1 := by
  have hIm : (Complex.exp (-Complex.I)).im = Real.sin (-1) := by
    have : -Complex.I = ((-1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  intro h
  rw [h] at hIm
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  rw [Real.sin_neg] at hIm
  simp only [Complex.one_im] at hIm
  linarith

theorem exp_neg_I_agrees :
    Complex.exp (-Complex.I) = NormedSpace.exp (-Complex.I) :=
  congrFun Complex.exp_eq_exp_ℂ _

theorem isTransport_exp_neg_I_via_general :
    IsTransport (Complex.exp (-Complex.I)) := by
  rw [exp_neg_I_agrees]
  exact isTransport_exp (by simp)

theorem restIsFree_separation :
    (∀ ε : ℝ, 0 < ε →
      ¬ MatrixHorizontalLift.RestsAtEnds (fun _ : ℝ => Complex.I) 1 ε) ∧
    IsRestTransport (Complex.exp (-Complex.I)) ∧
    Complex.exp (-Complex.I) ≠ 1 :=
  ⟨fun _ hε => constI_not_restsAtEnds hε,
   isRestTransport_of_isTransport isTransport_exp_neg_I,
   exp_neg_I_ne_one⟩

def expSkewSet : Set (unitary 𝔸) :=
  {u : unitary 𝔸 | ∃ a : 𝔸, star a = -a ∧ (u : 𝔸) = NormedSpace.exp a}

theorem closure_expSkew_le_restTransportSubgroup :
    Subgroup.closure (expSkewSet : Set (unitary 𝔸)) ≤ restTransportSubgroup := by
  rw [Subgroup.closure_le]
  rintro u ⟨a, ha, hu⟩
  exact mem_restTransportSubgroup_iff_isTransport.mpr (hu ▸ isTransport_exp ha)

open MatrixHorizontalLift in
theorem transport_joinedIn_unitary {u : 𝔸} (hu : IsTransport u) :
    JoinedIn (unitary 𝔸 : Set 𝔸) 1 u := by
  obtain ⟨T, C, A, g, hT, hC, hanti, hg0, hgT, hg⟩ := hu
  have hcont : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  have hunit : ∀ t ∈ Icc (0 : ℝ) T, g t ∈ unitary 𝔸 :=
    matrixLift_mem_unitary_Icc A g C hC hanti hg (by rw [hg0]; exact one_mem _)
  have hmaps : ∀ s : unitInterval, T * (s : ℝ) ∈ Icc (0 : ℝ) T := by
    intro s
    obtain ⟨hs0, hs1⟩ := s.2
    exact ⟨mul_nonneg hT.le hs0, by nlinarith⟩
  have hγ : Continuous fun s : unitInterval => g (T * (s : ℝ)) :=
    hcont.comp_continuous (continuous_const.mul continuous_subtype_val) hmaps
  refine ⟨⟨⟨fun s => g (T * (s : ℝ)), hγ⟩, ?_, ?_⟩, fun s => hunit _ (hmaps s)⟩
  · show g (T * ((0 : unitInterval) : ℝ)) = 1
    simp [hg0]
  · show g (T * ((1 : unitInterval) : ℝ)) = u
    simp [hgT]

theorem restTransportSubgroup_le_pathComponent (u : unitary 𝔸)
    (hu : u ∈ restTransportSubgroup) :
    u ∈ pathComponent (1 : unitary 𝔸) :=
  (transport_joinedIn_unitary
    (mem_restTransportSubgroup_iff_isTransport.mp hu)).joined_subtype

theorem isTransport_of_mem_unitary_complex {u : ℂ} (hu : u ∈ unitary ℂ) :
    IsTransport u := by
  have hstar : star u * u = 1 := (Unitary.mem_iff.mp hu).1
  have hsq : ‖u‖ * ‖u‖ = 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u‖ * ‖u‖ := by rw [norm_star]
      _ = ‖star u * u‖ := (norm_mul _ _).symm
      _ = ‖(1 : ℂ)‖ := by rw [hstar]
      _ = 1 := norm_one
  have h1 : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [h1] at h
    simpa using h
  have hanti : star ((Complex.arg u : ℂ) * Complex.I)
      = -((Complex.arg u : ℂ) * Complex.I) := by
    simp
  rw [← hexp, congrFun Complex.exp_eq_exp_ℂ _]
  exact isTransport_exp hanti

theorem restTransportSubgroup_complex_eq_top :
    (restTransportSubgroup : Subgroup (unitary ℂ)) = ⊤ := by
  ext u
  simp only [Subgroup.mem_top, iff_true, mem_restTransportSubgroup_iff_isTransport]
  exact isTransport_of_mem_unitary_complex u.2

theorem restTransportSubgroup_complex_ne_bot :
    (restTransportSubgroup : Subgroup (unitary ℂ)) ≠ ⊥ := by
  intro h
  have hmem : (⟨Complex.exp (-Complex.I),
      restTransport_mem_unitary restIsFree_separation.2.1⟩ : unitary ℂ)
      ∈ (⊥ : Subgroup (unitary ℂ)) := by
    rw [← h]; exact restIsFree_separation.2.1
  exact restIsFree_separation.2.2
    (congrArg Subtype.val (Subgroup.mem_bot.mp hmem))

def IsTransportOn (T : ℝ) (u : 𝔸) : Prop :=
  ∃ (C : ℝ≥0) (A g : ℝ → 𝔸),
    (∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C) ∧
    (∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t) ∧
    g 0 = 1 ∧ g T = u ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t

theorem isTransport_iff_exists_isTransportOn {u : 𝔸} :
    IsTransport u ↔ ∃ T, 0 < T ∧ IsTransportOn T u := by
  constructor
  · rintro ⟨T, C, A, g, hT, hC, hanti, hg0, hgT, hg⟩
    exact ⟨T, hT, C, A, g, hC, hanti, hg0, hgT, hg⟩
  · rintro ⟨T, hT, C, A, g, hC, hanti, hg0, hgT, hg⟩
    exact ⟨T, C, A, g, hT, hC, hanti, hg0, hgT, hg⟩

open MatrixHorizontalLift in
theorem isTransportOn_rescale {S T : ℝ} {u : 𝔸} (hS : 0 < S) (hT : 0 < T)
    (h : IsTransportOn T u) : IsTransportOn S u := by
  obtain ⟨C, A, g, hC, hanti, hg0, hgT, hg⟩ := h
  set c : ℝ := T / S with hcdef
  have hcpos : 0 < c := div_pos hT hS
  have hcS : c * S = T := div_mul_cancel₀ T (ne_of_gt hS)
  have hmaps : Set.MapsTo (fun s : ℝ => c * s) (Icc 0 S) (Icc 0 T) := by
    rintro s ⟨hs0, hs1⟩
    exact ⟨mul_nonneg hcpos.le hs0, hcS ▸ mul_le_mul_of_nonneg_left hs1 hcpos.le⟩
  have hφ : ∀ s ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt (fun s : ℝ => c * s) c (Icc 0 S) s := by
    intro s _
    simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
  have hcnn : ‖c‖₊ ≤ Real.toNNReal c := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', Real.norm_eq_abs,
      abs_of_pos hcpos]
    exact le_max_left _ _
  refine ⟨Real.toNNReal c * C, fun s => c • A (c * s), g ∘ (fun s : ℝ => c * s),
    ?_, ?_, ?_, ?_, matrixLift_reparam_cross A g (fun s : ℝ => c * s)
      (fun _ => c) S T hmaps hφ hg⟩
  · intro s hs
    show ‖c • A (c * s)‖₊ ≤ Real.toNNReal c * C
    calc ‖c • A (c * s)‖₊ ≤ ‖c‖₊ * ‖A (c * s)‖₊ := nnnorm_smul_le _ _
      _ ≤ Real.toNNReal c * C := mul_le_mul' hcnn (hC _ (hmaps hs))
  · intro s hs
    show star (c • A (c * s)) = -(c • A (c * s))
    rw [star_smul, star_trivial, hanti _ (hmaps hs), smul_neg]
  · show g (c * 0) = 1
    rw [mul_zero, hg0]
  · show g (c * S) = u
    rw [hcS, hgT]

theorem isTransport_iff_isTransportOn_one {u : 𝔸} :
    IsTransport u ↔ IsTransportOn 1 u := by
  constructor
  · intro h
    obtain ⟨T, hT, hOn⟩ := isTransport_iff_exists_isTransportOn.mp h
    exact isTransportOn_rescale one_pos hT hOn
  · intro h
    exact isTransport_iff_exists_isTransportOn.mpr ⟨1, one_pos, h⟩

@[simp] theorem mem_restTransportSubgroup_iff_isTransportOn_one {u : unitary 𝔸} :
    u ∈ restTransportSubgroup ↔ IsTransportOn 1 (u : 𝔸) :=
  isRestTransport_iff_isTransport.trans isTransport_iff_isTransportOn_one

example {a b : unitary 𝔸} (ha : IsTransport (a : 𝔸)) (hb : IsTransport (b : 𝔸)) :
    IsTransport ((a * b⁻¹ : unitary 𝔸) : 𝔸) :=
  mem_restTransportSubgroup_iff_isTransport.mp
    (mul_mem (mem_restTransportSubgroup_iff_isTransport.mpr ha)
      (inv_mem (mem_restTransportSubgroup_iff_isTransport.mpr hb)))

end RestIsFree

section RectangleHolonomy

theorem isTransport_mul {u v : 𝔸} (hu : IsTransport u) (hv : IsTransport v) :
    IsTransport (v * u) :=
  isTransport_of_isRestTransport
    (mul_mem_restTransport (isRestTransport_of_isTransport hu)
      (isRestTransport_of_isTransport hv))

theorem isTransport_one : IsTransport (1 : 𝔸) :=
  isTransport_of_isRestTransport one_mem_restTransport

theorem isTransport_star {u : 𝔸} (hu : IsTransport u) : IsTransport (star u) :=
  isTransport_of_isRestTransport
    (star_mem_restTransport (isRestTransport_of_isTransport hu))

theorem star_smul_eq_neg {a : 𝔸} (ha : star a = -a) (r : ℝ) :
    star (r • a) = -(r • a) := by
  rw [star_smul, star_trivial, ha, smul_neg]

theorem exp_mul_exp_neg (x : 𝔸) :
    NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl x).neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

noncomputable def rectHolonomy (a b : 𝔸) (S T : ℝ) : 𝔸 :=
  NormedSpace.exp (T • b) * NormedSpace.exp (S • a)
    * NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a))

theorem rectHolonomy_isTransport {a b : 𝔸} (ha : star a = -a) (hb : star b = -b)
    (S T : ℝ) : IsTransport (rectHolonomy a b S T) := by
  have h1 : IsTransport (NormedSpace.exp (T • b)) :=
    isTransport_exp (star_smul_eq_neg hb T)
  have h2 : IsTransport (NormedSpace.exp (S • a)) :=
    isTransport_exp (star_smul_eq_neg ha S)
  have h3 : IsTransport (NormedSpace.exp (-(T • b))) :=
    isTransport_exp (by rw [star_neg, star_smul_eq_neg hb T])
  have h4 : IsTransport (NormedSpace.exp (-(S • a))) :=
    isTransport_exp (by rw [star_neg, star_smul_eq_neg ha S])
  exact isTransport_mul h4 (isTransport_mul h3 (isTransport_mul h2 h1))

theorem rectHolonomy_eq_one_of_commute {a b : 𝔸} (h : Commute a b) (S T : ℝ) :
    rectHolonomy a b S T = 1 := by
  have hc : Commute (S • a) (-(T • b)) := ((h.smul_left S).smul_right T).neg_right
  have h23 : NormedSpace.exp (S • a) * NormedSpace.exp (-(T • b))
      = NormedSpace.exp (-(T • b)) * NormedSpace.exp (S • a) := hc.exp
  calc rectHolonomy a b S T
      = NormedSpace.exp (T • b) * NormedSpace.exp (S • a)
        * NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a)) := rfl
    _ = NormedSpace.exp (T • b) * (NormedSpace.exp (S • a)
          * NormedSpace.exp (-(T • b))) * NormedSpace.exp (-(S • a)) := by
        rw [mul_assoc (NormedSpace.exp (T • b))]
    _ = NormedSpace.exp (T • b) * (NormedSpace.exp (-(T • b))
          * NormedSpace.exp (S • a)) * NormedSpace.exp (-(S • a)) := by rw [h23]
    _ = (NormedSpace.exp (T • b) * NormedSpace.exp (-(T • b)))
          * (NormedSpace.exp (S • a) * NormedSpace.exp (-(S • a))) := by
        rw [← mul_assoc (NormedSpace.exp (T • b)), mul_assoc]
    _ = 1 := by rw [exp_mul_exp_neg, exp_mul_exp_neg, mul_one]

theorem rectHolonomy_eq_one_of_curvature_zero {a b : 𝔸} (hF : a * b - b * a = 0)
    (S T : ℝ) : rectHolonomy a b S T = 1 :=
  rectHolonomy_eq_one_of_commute ((commute_iff_eq a b).mpr (sub_eq_zero.mp hF)) S T

instance : StarModule ℝ (Quaternion ℝ) where
  star_smul r a := by rw [Quaternion.star_smul, star_trivial r]

def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatJ_re : quatJ.re = 0 := rfl

theorem star_quatI : star quatI = -quatI := by
  ext <;> simp [quatI]

theorem star_quatJ : star quatJ = -quatJ := by
  ext <;> simp [quatJ]

theorem quatI_not_commute_quatJ : ¬ Commute quatI quatJ := by
  intro h
  have h2 := congrArg (fun q : Quaternion ℝ => q.imK) h
  norm_num [quatI, quatJ] at h2

theorem quat_curvature_ne_zero : quatI * quatJ - quatJ * quatI ≠ 0 := by
  intro h
  exact quatI_not_commute_quatJ ((commute_iff_eq _ _).mpr (sub_eq_zero.mp h))

theorem norm_quatI : ‖quatI‖ = 1 := by
  have h : ‖quatI‖ * ‖quatI‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    simp [quatI, Quaternion.normSq_def']
  nlinarith [norm_nonneg quatI]

theorem norm_quatJ : ‖quatJ‖ = 1 := by
  have h : ‖quatJ‖ * ‖quatJ‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    simp [quatJ, Quaternion.normSq_def']
  nlinarith [norm_nonneg quatJ]

theorem exp_quarter_turn (q : Quaternion ℝ) (hre : q.re = 0) (hn : ‖q‖ = 1) :
    NormedSpace.exp ((Real.pi / 2) • q) = q := by
  have hpos : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hnorm : ‖(Real.pi / 2) • q‖ = Real.pi / 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hre' : ((Real.pi / 2) • q).re = 0 := by simp [hre]
  rw [Quaternion.exp_of_re_eq_zero _ hre', hnorm, Real.cos_pi_div_two,
    Real.sin_pi_div_two, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hpos),
    one_smul, Quaternion.coe_zero, zero_add]

theorem exp_neg_quarter_turn (q : Quaternion ℝ) (hre : q.re = 0) (hn : ‖q‖ = 1) :
    NormedSpace.exp (-((Real.pi / 2) • q)) = -q := by
  rw [← smul_neg]
  exact exp_quarter_turn (-q) (by simp [hre]) (by simpa using hn)

theorem rectHolonomy_quatI_quatJ :
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) = -1 := by
  simp only [rectHolonomy, exp_quarter_turn quatI rfl norm_quatI,
    exp_quarter_turn quatJ rfl norm_quatJ,
    exp_neg_quarter_turn quatI rfl norm_quatI,
    exp_neg_quarter_turn quatJ rfl norm_quatJ]
  ext <;> norm_num [quatI, quatJ, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one]

theorem rectHolonomy_quatI_quatJ_ne_one :
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) ≠ 1 := by
  rw [rectHolonomy_quatI_quatJ]
  intro h
  have h2 := congrArg (fun q : Quaternion ℝ => q.re) h
  norm_num [Quaternion.re_one] at h2

theorem quat_nonflat_separation :
    quatI * quatJ - quatJ * quatI ≠ 0 ∧
    IsTransport (rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2)) ∧
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) = -1 ∧
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) ≠ 1 :=
  ⟨quat_curvature_ne_zero,
   rectHolonomy_isTransport star_quatI star_quatJ _ _,
   rectHolonomy_quatI_quatJ,
   rectHolonomy_quatI_quatJ_ne_one⟩

theorem exp_axis_angle (n : Quaternion ℝ) (hre : n.re = 0) (hn : ‖n‖ = 1)
    (θ : ℝ) (hθ : 0 < θ) :
    NormedSpace.exp (θ • n) = ↑(Real.cos θ) + Real.sin θ • n := by
  have hnorm : ‖θ • n‖ = θ := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hθ]
  have hre' : (θ • n).re = 0 := by simp [hre]
  rw [Quaternion.exp_of_re_eq_zero _ hre', hnorm, smul_smul,
    div_mul_cancel₀ _ (ne_of_gt hθ)]

theorem normSq_split (u : Quaternion ℝ) :
    Quaternion.normSq u = u.re ^ 2 + Quaternion.normSq u.im := by
  simp [Quaternion.normSq_def', Quaternion.im]
  ring

theorem isTransport_of_mem_unitary_quaternion {u : Quaternion ℝ}
    (hu : u ∈ unitary (Quaternion ℝ)) : IsTransport u := by
  have hstar : star u * u = 1 := (Unitary.mem_iff.mp hu).1
  have hsq : ‖u‖ * ‖u‖ = 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u‖ * ‖u‖ := by rw [Quaternion.norm_star]
      _ = ‖star u * u‖ := (norm_mul _ _).symm
      _ = ‖(1 : Quaternion ℝ)‖ := by rw [hstar]
      _ = 1 := norm_one
  have hns : Quaternion.normSq u = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hsq]
  have hsplit := normSq_split u
  by_cases him : u.im = 0
  ·
    have hre2 : u.re ^ 2 = 1 := by
      rw [him] at hsplit; simpa [hns] using hsplit.symm
    have hu' : (↑u.re : Quaternion ℝ) = u := by
      conv_rhs => rw [← Quaternion.re_add_im u]
      rw [him, add_zero]
    have hfac : (u.re - 1) * (u.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · have h1 : u.re = 1 := by linarith
      rw [← hu', h1]
      simpa using isTransport_one
    · have h1 : u.re = -1 := by linarith
      have hpi := exp_axis_angle quatI rfl norm_quatI Real.pi Real.pi_pos
      rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero] at hpi
      rw [← hu', h1, ← hpi]
      exact isTransport_exp (Quaternion.star_eq_neg.mpr (by simp [quatI]))
  ·
    set m : ℝ := ‖u.im‖ with hmdef
    have hmpos : 0 < m := norm_pos_iff.mpr him
    set n : Quaternion ℝ := m⁻¹ • u.im with hndef
    have hnre : n.re = 0 := by simp [hndef]
    have hnn : ‖n‖ = 1 := by
      rw [hndef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmpos),
        ← hmdef, inv_mul_cancel₀ (ne_of_gt hmpos)]
    have hm2 : m ^ 2 = 1 - u.re ^ 2 := by
      have : Quaternion.normSq u.im = m * m := Quaternion.normSq_eq_norm_mul_self u.im
      rw [this] at hsplit
      nlinarith [hns, hsplit]
    have hre_lt : u.re < 1 := by nlinarith [hmpos]
    have hre_le : u.re ≤ 1 := le_of_lt hre_lt
    have hre_ge : -1 ≤ u.re := by nlinarith [hmpos]
    set θ : ℝ := Real.arccos u.re with hθdef
    have hθpos : 0 < θ := Real.arccos_pos.mpr hre_lt
    have hcos : Real.cos θ = u.re := Real.cos_arccos hre_ge hre_le
    have hsin : Real.sin θ = m := by
      rw [hθdef, Real.sin_arccos, ← hm2]
      exact Real.sqrt_sq hmpos.le
    have hexp : NormedSpace.exp (θ • n) = u := by
      rw [exp_axis_angle n hnre hnn θ hθpos, hcos, hsin, hndef, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hmpos), one_smul, Quaternion.re_add_im]
    rw [← hexp]
    exact isTransport_exp (Quaternion.star_eq_neg.mpr (by simp [hnre]))

theorem restTransportSubgroup_quaternion_eq_top :
    (restTransportSubgroup : Subgroup (unitary (Quaternion ℝ))) = ⊤ := by
  ext u
  simp only [Subgroup.mem_top, iff_true, mem_restTransportSubgroup_iff_isTransport]
  exact isTransport_of_mem_unitary_quaternion u.2

theorem quatI_mem_unitary : quatI ∈ unitary (Quaternion ℝ) := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;>
    · rw [star_quatI]
      ext <;> norm_num [quatI, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one]

theorem quatJ_mem_unitary : quatJ ∈ unitary (Quaternion ℝ) := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;>
    · rw [star_quatJ]
      ext <;> norm_num [quatJ, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one]

theorem restTransportSubgroup_quaternion_noncommutative :
    ∃ a b : unitary (Quaternion ℝ),
      a ∈ (restTransportSubgroup : Subgroup (unitary (Quaternion ℝ))) ∧
      b ∈ (restTransportSubgroup : Subgroup (unitary (Quaternion ℝ))) ∧
      a * b ≠ b * a := by
  refine ⟨⟨quatI, quatI_mem_unitary⟩, ⟨quatJ, quatJ_mem_unitary⟩,
    restTransportSubgroup_quaternion_eq_top ▸ Subgroup.mem_top _,
    restTransportSubgroup_quaternion_eq_top ▸ Subgroup.mem_top _, ?_⟩
  intro h
  exact quatI_not_commute_quatJ ((commute_iff_eq _ _).mpr (congrArg Subtype.val h))

end RectangleHolonomy

section ExistenceUniqueness

private theorem opNorm_mulOp_le {C : ℝ≥0} {A : ℝ → 𝔸} {S : Set ℝ}
    (hC : ∀ t ∈ S, ‖A t‖₊ ≤ C) :
    ∀ t ∈ S, ‖ContinuousLinearMap.mul ℝ 𝔸 (A t)‖ ≤ (C : ℝ) :=
  fun t ht => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 (A t)).trans
    (by exact_mod_cast hC t ht)

theorem exists_transport_of_coefficient {T : ℝ} (hT : 0 < T) {C : ℝ≥0} {A : ℝ → 𝔸}
    (hC : ∀ t, ‖A t‖₊ ≤ C) (hcont : Continuous A)
    (hanti : ∀ t, star (A t) = -A t) :
    ∃ g : ℝ → 𝔸, g 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) ∧
      IsTransport (g T) := by
  have hA' := opNorm_mulOp_le (S := Icc (0 : ℝ) T) (fun t _ => hC t)
  have hcont' : ∀ x : 𝔸,
      ContinuousOn (fun t => -(ContinuousLinearMap.mul ℝ 𝔸 (A t) x)) (Icc 0 T) := by
    intro x
    simp only [ContinuousLinearMap.mul_apply']
    exact ((hcont.mul continuous_const).neg).continuousOn
  obtain ⟨g, hg0, hgd⟩ := exists_horizontalLift_Icc_of_linear (E := 𝔸)
    (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (A t)) hT.le C hA' hcont' (1 : 𝔸)
  have hgd' : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc 0 T) t :=
    fun t ht => by simpa [ContinuousLinearMap.mul_apply'] using hgd t ht
  exact ⟨g, hg0, hgd',
    isTransport_endpoint hT (fun t _ => hC t) (fun t _ => hanti t) hg0 hgd'⟩

theorem transport_unique {T : ℝ} {C : ℝ≥0} {A g₁ g₂ : ℝ → 𝔸}
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hg₁ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g₁ (-(A t * g₁ t)) (Icc (0 : ℝ) T) t)
    (hg₂ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g₂ (-(A t * g₂ t)) (Icc (0 : ℝ) T) t)
    (h0 : g₁ 0 = g₂ 0) :
    Set.EqOn g₁ g₂ (Icc (0 : ℝ) T) := by
  refine horizontalLift_Icc_unique_of_linear (E := 𝔸)
    (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (A t)) C
    (fun t ht => opNorm_mulOp_le (S := Icc (0 : ℝ) T) hC t (Set.mem_Icc_of_Ico ht))
    (fun t ht => ?_) (fun t ht => ?_) h0
  · simpa [ContinuousLinearMap.mul_apply'] using hg₁ t ht
  · simpa [ContinuousLinearMap.mul_apply'] using hg₂ t ht

theorem transport_const_eq_exp {a : 𝔸} {T : ℝ} (_hT : 0 ≤ T) {g : ℝ → 𝔸}
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(a * g t)) (Icc (0 : ℝ) T) t) :
    Set.EqOn g (fun t => NormedSpace.exp (-(t • a))) (Icc (0 : ℝ) T) := by
  have hexp : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u : ℝ => NormedSpace.exp (-(u • a)))
        (-(a * NormedSpace.exp (-(t • a)))) (Icc (0 : ℝ) T) t := by
    intro t _
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) t
    have hcongr : ((-a) * NormedSpace.exp (t • (-a)))
        = -(a * NormedSpace.exp (-(t • a))) := by
      rw [smul_neg, neg_mul]
    refine ((h.congr_deriv hcongr).congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards with u
    rw [smul_neg]
  exact transport_unique (C := ‖a‖₊) (fun _ _ => le_rfl) hg hexp
    (by simpa [hg0] using (NormedSpace.exp_zero (𝔸 := 𝔸)).symm)

theorem star_exp_of_skew {x : 𝔸} (hx : star x = -x) :
    star (NormedSpace.exp x) = NormedSpace.exp (-x) := by
  rw [NormedSpace.star_exp, hx]

theorem rectHolonomy_eq_edge_composite {a b : 𝔸} (ha : star a = -a) (hb : star b = -b)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {gb gr : ℝ → 𝔸}
    (hgb0 : gb 0 = 1)
    (hgb : ∀ σ ∈ Icc (0 : ℝ) S, HasDerivWithinAt gb (-(a * gb σ)) (Icc (0 : ℝ) S) σ)
    (hgr0 : gr 0 = 1)
    (hgr : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt gr (-(b * gr τ)) (Icc (0 : ℝ) T) τ) :
    star (gr T) * star (gb S) * gr T * gb S = rectHolonomy a b S T := by
  have hbS : gb S = NormedSpace.exp (-(S • a)) :=
    transport_const_eq_exp hS hgb0 hgb ⟨hS, le_rfl⟩
  have hrT : gr T = NormedSpace.exp (-(T • b)) :=
    transport_const_eq_exp hT hgr0 hgr ⟨hT, le_rfl⟩
  have haS : star (-(S • a)) = -(-(S • a)) := by
    rw [star_neg, star_smul_eq_neg ha S]
  have hbT : star (-(T • b)) = -(-(T • b)) := by
    rw [star_neg, star_smul_eq_neg hb T]
  rw [hbS, hrT, star_exp_of_skew haS, star_exp_of_skew hbT, neg_neg, neg_neg]
  rfl

end ExistenceUniqueness

section PlanarConnections

variable (𝔸) in
structure PlanarConnection where
  A₁ : ℝ → ℝ → 𝔸
  A₂ : ℝ → ℝ → 𝔸
  bd : ℝ≥0
  bd₁ : ∀ s t, ‖A₁ s t‖₊ ≤ bd
  bd₂ : ∀ s t, ‖A₂ s t‖₊ ≤ bd
  cont₁ : Continuous (Function.uncurry A₁)
  cont₂ : Continuous (Function.uncurry A₂)
  anti₁ : ∀ s t, star (A₁ s t) = -A₁ s t
  anti₂ : ∀ s t, star (A₂ s t) = -A₂ s t

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

def bottom : ℝ → 𝔸 := fun σ => P.A₁ σ 0

def right (S : ℝ) : ℝ → 𝔸 := fun τ => P.A₂ S τ

def top (T : ℝ) : ℝ → 𝔸 := fun σ => P.A₁ σ T

def left : ℝ → 𝔸 := fun τ => P.A₂ 0 τ

theorem bottom_admissible :
    (∀ σ, ‖P.bottom σ‖₊ ≤ P.bd) ∧ Continuous P.bottom ∧
      (∀ σ, star (P.bottom σ) = -P.bottom σ) :=
  ⟨fun σ => P.bd₁ σ 0,
   P.cont₁.comp (continuous_id.prodMk continuous_const),
   fun σ => P.anti₁ σ 0⟩

theorem right_admissible (S : ℝ) :
    (∀ τ, ‖P.right S τ‖₊ ≤ P.bd) ∧ Continuous (P.right S) ∧
      (∀ τ, star (P.right S τ) = -P.right S τ) :=
  ⟨fun τ => P.bd₂ S τ,
   P.cont₂.comp (continuous_const.prodMk continuous_id),
   fun τ => P.anti₂ S τ⟩

theorem top_admissible (T : ℝ) :
    (∀ σ, ‖P.top T σ‖₊ ≤ P.bd) ∧ Continuous (P.top T) ∧
      (∀ σ, star (P.top T σ) = -P.top T σ) :=
  ⟨fun σ => P.bd₁ σ T,
   P.cont₁.comp (continuous_id.prodMk continuous_const),
   fun σ => P.anti₁ σ T⟩

theorem left_admissible :
    (∀ τ, ‖P.left τ‖₊ ≤ P.bd) ∧ Continuous P.left ∧
      (∀ τ, star (P.left τ) = -P.left τ) :=
  ⟨fun τ => P.bd₂ 0 τ,
   P.cont₂.comp (continuous_const.prodMk continuous_id),
   fun τ => P.anti₂ 0 τ⟩

theorem exists_rectangleHolonomy (P : PlanarConnection 𝔸) {S T : ℝ}
    (hS : 0 < S) (hT : 0 < T) :
    ∃ gb gr gt gl : ℝ → 𝔸,
      (gb 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) S,
        HasDerivWithinAt gb (-(P.bottom σ * gb σ)) (Icc (0 : ℝ) S) σ) ∧
      (gr 0 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt gr (-(P.right S τ * gr τ)) (Icc (0 : ℝ) T) τ) ∧
      (gt 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) S,
        HasDerivWithinAt gt (-(P.top T σ * gt σ)) (Icc (0 : ℝ) S) σ) ∧
      (gl 0 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt gl (-(P.left τ * gl τ)) (Icc (0 : ℝ) T) τ) ∧
      IsTransport (star (gl T) * star (gt S) * gr T * gb S) := by
  obtain ⟨hbB, hbC, hbA⟩ := P.bottom_admissible
  obtain ⟨hrB, hrC, hrA⟩ := P.right_admissible S
  obtain ⟨htB, htC, htA⟩ := P.top_admissible T
  obtain ⟨hlB, hlC, hlA⟩ := P.left_admissible
  obtain ⟨gb, hgb0, hgbd, hgbT⟩ := exists_transport_of_coefficient hS hbB hbC hbA
  obtain ⟨gr, hgr0, hgrd, hgrT⟩ := exists_transport_of_coefficient hT hrB hrC hrA
  obtain ⟨gt, hgt0, hgtd, hgtT⟩ := exists_transport_of_coefficient hS htB htC htA
  obtain ⟨gl, hgl0, hgld, hglT⟩ := exists_transport_of_coefficient hT hlB hlC hlA
  exact ⟨gb, gr, gt, gl, ⟨hgb0, hgbd⟩, ⟨hgr0, hgrd⟩, ⟨hgt0, hgtd⟩, ⟨hgl0, hgld⟩,
    isTransport_mul hgbT (isTransport_mul hgrT
      (isTransport_mul (isTransport_star hgtT) (isTransport_star hglT)))⟩

theorem rectangleHolonomy_well_defined (P : PlanarConnection 𝔸) {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    {gb gr gt gl gb' gr' gt' gl' : ℝ → 𝔸}
    (hgb0 : gb 0 = 1) (hgb : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gb (-(P.bottom σ * gb σ)) (Icc (0 : ℝ) S) σ)
    (hgr0 : gr 0 = 1) (hgr : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-(P.right S τ * gr τ)) (Icc (0 : ℝ) T) τ)
    (hgt0 : gt 0 = 1) (hgt : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt (-(P.top T σ * gt σ)) (Icc (0 : ℝ) S) σ)
    (hgl0 : gl 0 = 1) (hgl : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl (-(P.left τ * gl τ)) (Icc (0 : ℝ) T) τ)
    (hgb0' : gb' 0 = 1) (hgb' : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gb' (-(P.bottom σ * gb' σ)) (Icc (0 : ℝ) S) σ)
    (hgr0' : gr' 0 = 1) (hgr' : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr' (-(P.right S τ * gr' τ)) (Icc (0 : ℝ) T) τ)
    (hgt0' : gt' 0 = 1) (hgt' : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt' (-(P.top T σ * gt' σ)) (Icc (0 : ℝ) S) σ)
    (hgl0' : gl' 0 = 1) (hgl' : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl' (-(P.left τ * gl' τ)) (Icc (0 : ℝ) T) τ) :
    star (gl T) * star (gt S) * gr T * gb S
      = star (gl' T) * star (gt' S) * gr' T * gb' S := by
  have eb : gb S = gb' S :=
    transport_unique (C := P.bd) (fun σ _ => (P.bottom_admissible).1 σ) hgb hgb'
      (hgb0.trans hgb0'.symm) ⟨hS, le_rfl⟩
  have er : gr T = gr' T :=
    transport_unique (C := P.bd) (fun τ _ => (P.right_admissible S).1 τ) hgr hgr'
      (hgr0.trans hgr0'.symm) ⟨hT, le_rfl⟩
  have et : gt S = gt' S :=
    transport_unique (C := P.bd) (fun σ _ => (P.top_admissible T).1 σ) hgt hgt'
      (hgt0.trans hgt0'.symm) ⟨hS, le_rfl⟩
  have el : gl T = gl' T :=
    transport_unique (C := P.bd) (fun τ _ => (P.left_admissible).1 τ) hgl hgl'
      (hgl0.trans hgl0'.symm) ⟨hT, le_rfl⟩
  rw [eb, er, et, el]

def constPlanar (a b : 𝔸) (ha : star a = -a) (hb : star b = -b) :
    PlanarConnection 𝔸 where
  A₁ := fun _ _ => a
  A₂ := fun _ _ => b
  bd := max ‖a‖₊ ‖b‖₊
  bd₁ := fun _ _ => le_max_left _ _
  bd₂ := fun _ _ => le_max_right _ _
  cont₁ := continuous_const
  cont₂ := continuous_const
  anti₁ := fun _ _ => ha
  anti₂ := fun _ _ => hb

theorem constPlanar_rectangleHolonomy (a b : 𝔸) (ha : star a = -a) (hb : star b = -b)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {gb gr gt gl : ℝ → 𝔸}
    (hgb0 : gb 0 = 1) (hgb : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gb (-((constPlanar a b ha hb).bottom σ * gb σ)) (Icc (0 : ℝ) S) σ)
    (hgr0 : gr 0 = 1) (hgr : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-((constPlanar a b ha hb).right S τ * gr τ)) (Icc (0 : ℝ) T) τ)
    (hgt0 : gt 0 = 1) (hgt : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt (-((constPlanar a b ha hb).top T σ * gt σ)) (Icc (0 : ℝ) S) σ)
    (hgl0 : gl 0 = 1) (hgl : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl (-((constPlanar a b ha hb).left τ * gl τ)) (Icc (0 : ℝ) T) τ) :
    star (gl T) * star (gt S) * gr T * gb S = rectHolonomy a b S T := by
  have hgb' : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gb (-(a * gb σ)) (Icc (0 : ℝ) S) σ := hgb
  have hgt' : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt (-(a * gt σ)) (Icc (0 : ℝ) S) σ := hgt
  have hgr' : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-(b * gr τ)) (Icc (0 : ℝ) T) τ := hgr
  have hgl' : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl (-(b * gl τ)) (Icc (0 : ℝ) T) τ := hgl
  have et : gt S = gb S :=
    transport_unique (C := ‖a‖₊) (fun _ _ => le_rfl) hgt' hgb'
      (hgt0.trans hgb0.symm) ⟨hS, le_rfl⟩
  have el : gl T = gr T :=
    transport_unique (C := ‖b‖₊) (fun _ _ => le_rfl) hgl' hgr'
      (hgl0.trans hgr0.symm) ⟨hT, le_rfl⟩
  rw [et, el]
  exact rectHolonomy_eq_edge_composite ha hb hS hT hgb0 hgb' hgr0 hgr'

end PlanarConnection

theorem transport_zero_eq_one {T : ℝ} (hT : 0 ≤ T) {g : ℝ → 𝔸} (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-((0 : 𝔸) * g t)) (Icc (0 : ℝ) T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, g t = 1 := by
  intro t ht
  simpa using transport_const_eq_exp (a := (0 : 𝔸)) hT hg0 hg ht

theorem isTransport_mem_unitary {u : 𝔸} (hu : IsTransport u) : u ∈ unitary 𝔸 :=
  restTransport_mem_unitary (isRestTransport_of_isTransport hu)

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem edge_lift_mem_unitary {T : ℝ} (hT : 0 ≤ T) {A g : ℝ → 𝔸} {C : ℝ≥0}
    (hC : ∀ t, ‖A t‖₊ ≤ C) (hanti : ∀ t, star (A t) = -A t)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    g T ∈ unitary 𝔸 :=
  matrixLift_mem_unitary_Icc A g C (fun t _ => hC t) (fun t _ => hanti t) hg
    (by rw [hg0]; exact one_mem _) T ⟨hT, le_rfl⟩

theorem rectangleHolonomy_width_zero {T : ℝ} (hT : 0 ≤ T) {gb gr gt gl : ℝ → 𝔸}
    (hgb0 : gb 0 = 1) (hgr0 : gr 0 = 1) (hgt0 : gt 0 = 1) (hgl0 : gl 0 = 1)
    (hgr : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-(P.right 0 τ * gr τ)) (Icc (0 : ℝ) T) τ)
    (hgl : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl (-(P.left τ * gl τ)) (Icc (0 : ℝ) T) τ) :
    star (gl T) * star (gt 0) * gr T * gb 0 = 1 := by
  have hgr' : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-(P.left τ * gr τ)) (Icc (0 : ℝ) T) τ := hgr
  have el : gl T = gr T :=
    transport_unique (C := P.bd) (fun τ _ => (P.left_admissible).1 τ) hgl hgr'
      (hgl0.trans hgr0.symm) ⟨hT, le_rfl⟩
  have hunit : gr T ∈ unitary 𝔸 :=
    edge_lift_mem_unitary hT (P.left_admissible).1 (P.left_admissible).2.2 hgr0 hgr'
  rw [el, hgt0, hgb0, star_one, mul_one, mul_one]
  exact (Unitary.mem_iff.mp hunit).1

theorem rectangleHolonomy_height_zero {S : ℝ} (hS : 0 ≤ S) {gb gr gt gl : ℝ → 𝔸}
    (hgb0 : gb 0 = 1) (hgr0 : gr 0 = 1) (hgt0 : gt 0 = 1) (hgl0 : gl 0 = 1)
    (hgb : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gb (-(P.bottom σ * gb σ)) (Icc (0 : ℝ) S) σ)
    (hgt : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt (-(P.top 0 σ * gt σ)) (Icc (0 : ℝ) S) σ) :
    star (gl 0) * star (gt S) * gr 0 * gb S = 1 := by
  have hgt' : ∀ σ ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt gt (-(P.bottom σ * gt σ)) (Icc (0 : ℝ) S) σ := hgt
  have et : gt S = gb S :=
    transport_unique (C := P.bd) (fun σ _ => (P.bottom_admissible).1 σ) hgt' hgb
      (hgt0.trans hgb0.symm) ⟨hS, le_rfl⟩
  have hunit : gb S ∈ unitary 𝔸 :=
    edge_lift_mem_unitary hS (P.bottom_admissible).1 (P.bottom_admissible).2.2
      hgb0 hgb
  rw [et, hgl0, hgr0, star_one, mul_one, one_mul]
  exact (Unitary.mem_iff.mp hunit).1

theorem rectangleHolonomy_second_component_zero (hA₂ : ∀ s t, P.A₂ s t = 0)
    {S T : ℝ} (hT : 0 ≤ T) {gb gr gt gl : ℝ → 𝔸}
    (hgr0 : gr 0 = 1) (hgl0 : gl 0 = 1)
    (hgr : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gr (-(P.right S τ * gr τ)) (Icc (0 : ℝ) T) τ)
    (hgl : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt gl (-(P.left τ * gl τ)) (Icc (0 : ℝ) T) τ) :
    star (gl T) * star (gt S) * gr T * gb S = star (gt S) * gb S := by
  have hr0 : P.right S = fun _ => (0 : 𝔸) := funext fun τ => hA₂ S τ
  have hl0 : P.left = fun _ => (0 : 𝔸) := funext fun τ => hA₂ 0 τ
  have hgrT : gr T = 1 :=
    transport_zero_eq_one hT hgr0 (by simpa [hr0] using hgr) T ⟨hT, le_rfl⟩
  have hglT : gl T = 1 :=
    transport_zero_eq_one hT hgl0 (by simpa [hl0] using hgl) T ⟨hT, le_rfl⟩
  rw [hgrT, hglT, star_one, one_mul, mul_one]

end PlanarConnection

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem rectangleHolonomy_reverse (gb gr gt gl : ℝ → 𝔸) (S T : ℝ) :
    star (star (gl T) * star (gt S) * gr T * gb S)
      = star (gb S) * star (gr T) * gt S * gl T := by
  simp only [star_mul, star_star]
  rw [mul_assoc, mul_assoc]

theorem rectangleHolonomy_mul_reverse {u : 𝔸} (hu : IsTransport u) :
    star u * u = 1 :=
  (Unitary.mem_iff.mp (isTransport_mem_unitary hu)).1

end PlanarConnection

def holonomySet (P : PlanarConnection 𝔸) : Set (unitary 𝔸) :=
  {u : unitary 𝔸 | ∃ S T : ℝ, 0 < S ∧ 0 < T ∧
    ∃ gb gr gt gl : ℝ → 𝔸,
      (gb 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) S,
        HasDerivWithinAt gb (-(P.bottom σ * gb σ)) (Icc (0 : ℝ) S) σ) ∧
      (gr 0 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt gr (-(P.right S τ * gr τ)) (Icc (0 : ℝ) T) τ) ∧
      (gt 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) S,
        HasDerivWithinAt gt (-(P.top T σ * gt σ)) (Icc (0 : ℝ) S) σ) ∧
      (gl 0 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt gl (-(P.left τ * gl τ)) (Icc (0 : ℝ) T) τ) ∧
      (u : 𝔸) = star (gl T) * star (gt S) * gr T * gb S}

theorem closure_holonomySet_le (P : PlanarConnection 𝔸) :
    Subgroup.closure (holonomySet P) ≤ restTransportSubgroup := by
  rw [Subgroup.closure_le]
  rintro u ⟨S, T, hS, hT, gb, gr, gt, gl, ⟨hgb0, hgb⟩, ⟨hgr0, hgr⟩,
    ⟨hgt0, hgt⟩, ⟨hgl0, hgl⟩, hval⟩
  refine mem_restTransportSubgroup_iff_isTransport.mpr ?_
  rw [hval]
  have hbT : IsTransport (gb S) :=
    isTransport_endpoint (C := P.bd) hS (fun σ _ => (P.bottom_admissible).1 σ)
      (fun σ _ => (P.bottom_admissible).2.2 σ) hgb0 hgb
  have hrT : IsTransport (gr T) :=
    isTransport_endpoint (C := P.bd) hT (fun τ _ => (P.right_admissible S).1 τ)
      (fun τ _ => (P.right_admissible S).2.2 τ) hgr0 hgr
  have htT : IsTransport (gt S) :=
    isTransport_endpoint (C := P.bd) hS (fun σ _ => (P.top_admissible T).1 σ)
      (fun σ _ => (P.top_admissible T).2.2 σ) hgt0 hgt
  have hlT : IsTransport (gl T) :=
    isTransport_endpoint (C := P.bd) hT (fun τ _ => (P.left_admissible).1 τ)
      (fun τ _ => (P.left_admissible).2.2 τ) hgl0 hgl
  exact isTransport_mul hbT (isTransport_mul hrT
    (isTransport_mul (isTransport_star htT) (isTransport_star hlT)))

theorem hasDerivWithinAt_exp_neg_smul (a : 𝔸) (T : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u : ℝ => NormedSpace.exp (-(u • a)))
        (-(a * NormedSpace.exp (-(t • a)))) (Icc (0 : ℝ) T) t := by
  intro t _
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) t
  have hcongr : ((-a) * NormedSpace.exp (t • (-a)))
      = -(a * NormedSpace.exp (-(t • a))) := by rw [smul_neg, neg_mul]
  refine ((h.congr_deriv hcongr).congr_of_eventuallyEq ?_).hasDerivWithinAt
  filter_upwards with u
  rw [smul_neg]

theorem rectHolonomy_mem_holonomySet (a b : 𝔸) (ha : star a = -a) (hb : star b = -b)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (⟨rectHolonomy a b S T,
      isTransport_mem_unitary (rectHolonomy_isTransport ha hb S T)⟩ : unitary 𝔸)
      ∈ holonomySet (PlanarConnection.constPlanar a b ha hb) := by
  refine ⟨S, T, hS, hT, fun t => NormedSpace.exp (-(t • a)),
    fun t => NormedSpace.exp (-(t • b)), fun t => NormedSpace.exp (-(t • a)),
    fun t => NormedSpace.exp (-(t • b)),
    ⟨by simp, hasDerivWithinAt_exp_neg_smul a S⟩,
    ⟨by simp, hasDerivWithinAt_exp_neg_smul b T⟩,
    ⟨by simp, hasDerivWithinAt_exp_neg_smul a S⟩,
    ⟨by simp, hasDerivWithinAt_exp_neg_smul b T⟩, ?_⟩
  have haS : star (-(S • a)) = -(-(S • a)) := by
    rw [star_neg, star_smul_eq_neg ha S]
  have hbT : star (-(T • b)) = -(-(T • b)) := by
    rw [star_neg, star_smul_eq_neg hb T]
  show rectHolonomy a b S T
    = star (NormedSpace.exp (-(T • b))) * star (NormedSpace.exp (-(S • a)))
      * NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a))
  rw [star_exp_of_skew haS, star_exp_of_skew hbT, neg_neg, neg_neg]
  rfl

theorem quaternion_holonomySet_ne_one :
    ∃ u : unitary (Quaternion ℝ),
      u ∈ holonomySet (PlanarConnection.constPlanar quatI quatJ star_quatI star_quatJ) ∧
      (u : Quaternion ℝ) ≠ 1 := by
  have hpi : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨_, rectHolonomy_mem_holonomySet quatI quatJ star_quatI star_quatJ hpi hpi, ?_⟩
  exact rectHolonomy_quatI_quatJ_ne_one

theorem norm_transport_sub_one_le {T : ℝ} (hT : 0 ≤ T) {K : ℝ} {A g : ℝ → 𝔸}
    (hK : ∀ t ∈ Icc (0 : ℝ) T, ‖A t * g t‖ ≤ K)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖g T - 1‖ ≤ K * T := by
  have hconv : Convex ℝ (Icc (0 : ℝ) T) := convex_Icc 0 T
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖-(A t * g t)‖ ≤ K := by
    intro t ht; rw [norm_neg]; exact hK t ht
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound h0 hTmem
  rwa [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hT] at this

theorem norm_transport_sub_one_le' {T : ℝ} (hT : 0 ≤ T) {C M : ℝ} {A g : ℝ → 𝔸}
    (_hMnn : 0 ≤ M)
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ M)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖g T - 1‖ ≤ C * M * T :=
  norm_transport_sub_one_le hT
    (fun t ht => (norm_mul_le _ _).trans
      (mul_le_mul (hC t ht) (hM t ht) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, hT⟩))))
    hg0 hg

theorem norm_mul_sub_one_le {x y : 𝔸} {a b M : ℝ}
    (hx : ‖x - 1‖ ≤ a) (hy : ‖y - 1‖ ≤ b) (hxM : ‖x‖ ≤ M) (hMnn : 0 ≤ M) :
    ‖x * y - 1‖ ≤ M * b + a := by
  have hsplit : x * y - 1 = x * (y - 1) + (x - 1) := by
    rw [mul_sub, mul_one]; abel
  have h1 : ‖x * (y - 1)‖ ≤ M * b :=
    (norm_mul_le _ _).trans (mul_le_mul hxM hy (norm_nonneg _) hMnn)
  calc ‖x * y - 1‖ = ‖x * (y - 1) + (x - 1)‖ := by rw [hsplit]
    _ ≤ ‖x * (y - 1)‖ + ‖x - 1‖ := norm_add_le _ _
    _ ≤ M * b + a := add_le_add h1 hx

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸] in
theorem transport_zero_window {A g : ℝ → 𝔸} (hg0 : g 0 = 1) :
    ‖g 0 - 1‖ = 0 := by rw [hg0, sub_self, norm_zero]

theorem norm_transport_le_exp {T C : ℝ} {A g : ℝ → 𝔸}
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ ‖g 0‖ * Real.exp (C * t) := by
  intro t ht
  have hcont : ContinuousOn g (Icc 0 T) := HasDerivWithinAt.continuousOn hg
  have hright : ∀ x ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A x * g x)) (Ici x) x := fun x hx =>
    (hg x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  have hbound : ∀ x ∈ Ico (0 : ℝ) T, ‖-(A x * g x)‖ ≤ C * ‖g x‖ + 0 := by
    intro x hx
    rw [norm_neg, add_zero]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC x (Set.Ico_subset_Icc_self hx)) (norm_nonneg _))
  have := norm_le_gronwallBound_of_norm_deriv_right_le hcont hright
    (le_refl ‖g 0‖) hbound t ht
  rwa [gronwallBound_ε0, sub_zero] at this

theorem norm_transport_sub_one_le_of_coefficient {T C : ℝ} (hT : 0 ≤ T)
    (hCnn : 0 ≤ C) {A g : ℝ → 𝔸}
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖g T - 1‖ ≤ C * (‖(1 : 𝔸)‖ * Real.exp (C * T)) * T := by
  have hM : ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ ‖(1 : 𝔸)‖ * Real.exp (C * T) := by
    intro t ht
    refine (norm_transport_le_exp hC hg t ht).trans ?_
    rw [hg0]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hCnn)) (norm_nonneg _)
  exact norm_transport_sub_one_le' hT
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hC hM hg0 hg

theorem norm_mul4_sub_one_le {x y z w : 𝔸} {a b c d M : ℝ}
    (hx : ‖x - 1‖ ≤ a) (hy : ‖y - 1‖ ≤ b) (hz : ‖z - 1‖ ≤ c) (hw : ‖w - 1‖ ≤ d)
    (hxM : ‖x‖ ≤ M) (hxyM : ‖x * y‖ ≤ M) (hxyzM : ‖x * y * z‖ ≤ M)
    (hMnn : 0 ≤ M) :
    ‖x * y * z * w - 1‖ ≤ M * d + (M * c + (M * b + a)) :=
  norm_mul_sub_one_le
    (norm_mul_sub_one_le (norm_mul_sub_one_le hx hy hxM hMnn) hz hxyM hMnn)
    hw hxyzM hMnn

theorem transport_integral_form {T : ℝ} (hT : 0 ≤ T) {A g : ℝ → 𝔸}
    (hAc : ContinuousOn A (Icc 0 T))
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    g T = 1 - ∫ t in (0 : ℝ)..T, A t * g t := by
  have hcont : ContinuousOn g (Icc 0 T) := HasDerivWithinAt.continuousOn hg
  have hprod : ContinuousOn (fun t => A t * g t) (Icc 0 T) := hAc.mul hcont
  have hint : IntervalIntegrable (fun t => A t * g t) MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hT]
  have hright : ∀ x ∈ Ioo (0 : ℝ) T,
      HasDerivWithinAt g (-(A x * g x)) (Ioi x) x := fun x hx =>
    ((hg x (Set.Ioo_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (Set.Ioo_subset_Ico_self hx))).mono Set.Ioi_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont hright
    hint.neg
  rw [intervalIntegral.integral_neg, hg0] at hftc
  linear_combination (norm := module) -hftc

theorem norm_transport_sub_first_order_le {T C : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C)
    {A g : ℝ → 𝔸} (hAc : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖g T - (1 - ∫ t in (0 : ℝ)..T, A t)‖
      ≤ C * (C * (‖(1 : 𝔸)‖ * Real.exp (C * T)) * T) * T := by
  set M : ℝ := ‖(1 : 𝔸)‖ * Real.exp (C * T) with hMdef
  have hMnn : 0 ≤ M := mul_nonneg (norm_norm (1 : 𝔸) ▸ norm_nonneg _)
    (Real.exp_pos _).le
  have hcont : ContinuousOn g (Icc 0 T) := HasDerivWithinAt.continuousOn hg
  have hseg : ∀ t ∈ Icc (0 : ℝ) T, ‖g t - 1‖ ≤ C * M * t := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc le_rfl ht.2
    have hgt : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt g (-(A s * g s)) (Icc (0 : ℝ) t) s :=
      fun s hs => (hg s (hsub hs)).mono hsub
    have hMt : ∀ s ∈ Icc (0 : ℝ) t, ‖g s‖ ≤ M := by
      intro s hs
      refine (norm_transport_le_exp (fun r hr => hC r (hsub hr)) hgt s hs).trans ?_
      rw [hg0, hMdef]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((hs.2).trans ht.2) hCnn)) (norm_nonneg _)
    exact norm_transport_sub_one_le' ht.1 hMnn
      (fun s hs => hC s (hsub hs)) hMt hg0 hgt
  have hAint : IntervalIntegrable A MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hT]
  have hAgint : IntervalIntegrable (fun t => A t * g t) MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]; exact hAc.mul hcont
  have hkey : g T - (1 - ∫ t in (0 : ℝ)..T, A t)
      = -∫ t in (0 : ℝ)..T, (A t * g t - A t) := by
    rw [transport_integral_form hT hAc hg0 hg, intervalIntegral.integral_sub hAgint hAint]
    abel
  rw [hkey, norm_neg]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖A t * g t - A t‖ ≤ C * (C * M * T) := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hfac : A t * g t - A t = A t * (g t - 1) := by rw [mul_sub, mul_one]
    rw [hfac]
    refine (norm_mul_le _ _).trans (mul_le_mul (hC t htIcc) ?_ (norm_nonneg _) hCnn)
    exact (hseg t htIcc).trans
      (mul_le_mul_of_nonneg_left htIcc.2 (mul_nonneg hCnn hMnn))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [sub_zero, abs_of_nonneg hT] at this

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

noncomputable def firstOrderTerm (S T : ℝ) : 𝔸 :=
  (∫ σ in (0 : ℝ)..S, (P.A₁ σ T - P.A₁ σ 0))
    - ∫ τ in (0 : ℝ)..T, (P.A₂ S τ - P.A₂ 0 τ)

theorem norm_firstOrderTerm_le {L : ℝ}
    (hL₁ : ∀ σ t t' : ℝ, ‖P.A₁ σ t - P.A₁ σ t'‖ ≤ L * |t - t'|)
    (hL₂ : ∀ s s' τ : ℝ, ‖P.A₂ s τ - P.A₂ s' τ‖ ≤ L * |s - s'|)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ‖P.firstOrderTerm S T‖ ≤ L * T * S + L * S * T := by
  have h₁ : ‖∫ σ in (0 : ℝ)..S, (P.A₁ σ T - P.A₁ σ 0)‖ ≤ L * T * S := by
    have hb : ∀ σ ∈ Set.uIoc (0 : ℝ) S, ‖P.A₁ σ T - P.A₁ σ 0‖ ≤ L * T := by
      intro σ _
      simpa [abs_of_nonneg hT] using hL₁ σ T 0
    simpa [abs_of_nonneg hS] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h₂ : ‖∫ τ in (0 : ℝ)..T, (P.A₂ S τ - P.A₂ 0 τ)‖ ≤ L * S * T := by
    have hb : ∀ τ ∈ Set.uIoc (0 : ℝ) T, ‖P.A₂ S τ - P.A₂ 0 τ‖ ≤ L * S := by
      intro τ _
      simpa [abs_of_nonneg hS] using hL₂ S 0 τ
    simpa [abs_of_nonneg hT] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem constPlanar_firstOrderTerm (a b : 𝔸) (ha : star a = -a) (hb : star b = -b)
    (S T : ℝ) : (constPlanar a b ha hb).firstOrderTerm S T = 0 := by
  simp [firstOrderTerm, constPlanar]

end PlanarConnection

theorem star_intervalIntegral (f : ℝ → 𝔸) {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    star (∫ t in a..b, f t) = ∫ t in a..b, star (f t) := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm
    ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) hf
  simpa using h.symm

theorem norm_star_transport_sub_first_order_le [NormedStarGroup 𝔸]
    {T C : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C) {A g : ℝ → 𝔸}
    (hAc : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hanti : ∀ t, star (A t) = -A t)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖star (g T) - (1 + ∫ t in (0 : ℝ)..T, A t)‖
      ≤ C * (C * (‖(1 : 𝔸)‖ * Real.exp (C * T)) * T) * T := by
  have hAint : IntervalIntegrable A MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hT]
  have hflip : star (1 - ∫ t in (0 : ℝ)..T, A t)
      = 1 + ∫ t in (0 : ℝ)..T, A t := by
    rw [star_sub, star_one, star_intervalIntegral A hAint]
    simp only [hanti]
    rw [intervalIntegral.integral_neg, sub_neg_eq_add]
  rw [← hflip, ← star_sub, norm_star]
  exact norm_transport_sub_first_order_le hT hCnn hAc hC hg0 hg

theorem norm_mul_sub_one_sub_add_le {x y X Y : 𝔸} {rx ry mx my : ℝ}
    (hx : ‖x - (1 + X)‖ ≤ rx) (hy : ‖y - (1 + Y)‖ ≤ ry)
    (hX : ‖X‖ ≤ mx) (hY : ‖Y‖ ≤ my) :
    ‖x * y - (1 + (X + Y))‖
      ≤ ry + rx + mx * my + mx * ry + rx * my + rx * ry := by
  set u : 𝔸 := x - (1 + X) with hu
  set v : 𝔸 := y - (1 + Y) with hv
  have hxe : x = 1 + X + u := by rw [hu]; abel
  have hye : y = 1 + Y + v := by rw [hv]; abel
  have hexp : x * y - (1 + (X + Y))
      = v + u + X * Y + X * v + u * Y + u * v := by
    rw [hxe, hye]; noncomm_ring
  rw [hexp]
  have hunn : ‖u‖ ≤ rx := hx
  have hvnn : ‖v‖ ≤ ry := hy
  calc ‖v + u + X * Y + X * v + u * Y + u * v‖
      ≤ ‖v + u + X * Y + X * v + u * Y‖ + ‖u * v‖ := norm_add_le _ _
    _ ≤ (‖v + u + X * Y + X * v‖ + ‖u * Y‖) + ‖u * v‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((‖v + u + X * Y‖ + ‖X * v‖) + ‖u * Y‖) + ‖u * v‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (((‖v + u‖ + ‖X * Y‖) + ‖X * v‖) + ‖u * Y‖) + ‖u * v‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((((‖v‖ + ‖u‖) + ‖X * Y‖) + ‖X * v‖) + ‖u * Y‖) + ‖u * v‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((((ry + rx) + mx * my) + mx * ry) + rx * my) + rx * ry := by
        gcongr <;>
          first
            | exact hvnn
            | exact hunn
            | exact (norm_mul_le _ _).trans
                (mul_le_mul hX hY (norm_nonneg _) (le_trans (norm_nonneg _) hX))
            | exact (norm_mul_le _ _).trans
                (mul_le_mul hX hvnn (norm_nonneg _) (le_trans (norm_nonneg _) hX))
            | exact (norm_mul_le _ _).trans
                (mul_le_mul hunn hY (norm_nonneg _) (le_trans (norm_nonneg _) hunn))
            | exact (norm_mul_le _ _).trans
                (mul_le_mul hunn hvnn (norm_nonneg _) (le_trans (norm_nonneg _) hunn))
    _ = ry + rx + mx * my + mx * ry + rx * my + rx * ry := by ring

def prodErr (rA mA rB mB : ℝ) : ℝ :=
  rB + rA + mA * mB + mA * rB + rA * mB + rA * rB

theorem norm_mul_sub_one_sub_add_le' {x y X Y : 𝔸} {rx ry mx my : ℝ}
    (hx : ‖x - (1 + X)‖ ≤ rx) (hy : ‖y - (1 + Y)‖ ≤ ry)
    (hX : ‖X‖ ≤ mx) (hY : ‖Y‖ ≤ my) :
    ‖x * y - (1 + (X + Y))‖ ≤ prodErr rx mx ry my :=
  norm_mul_sub_one_sub_add_le hx hy hX hY

theorem norm_mul4_sub_one_sub_add_le {x y z w X Y Z W : 𝔸}
    {rx ry rz rw mx my mz mw : ℝ}
    (hx : ‖x - (1 + X)‖ ≤ rx) (hy : ‖y - (1 + Y)‖ ≤ ry)
    (hz : ‖z - (1 + Z)‖ ≤ rz) (hw : ‖w - (1 + W)‖ ≤ rw)
    (hX : ‖X‖ ≤ mx) (hY : ‖Y‖ ≤ my) (hZ : ‖Z‖ ≤ mz) (hW : ‖W‖ ≤ mw) :
    ‖x * y * z * w - (1 + (X + Y + Z + W))‖
      ≤ prodErr (prodErr (prodErr rx mx ry my) (mx + my) rz mz)
          (mx + my + mz) rw mw := by
  have hXY : ‖X + Y‖ ≤ mx + my := (norm_add_le _ _).trans (add_le_add hX hY)
  have hXYZ : ‖X + Y + Z‖ ≤ mx + my + mz :=
    (norm_add_le _ _).trans (add_le_add hXY hZ)
  have h1 : ‖x * y - (1 + (X + Y))‖ ≤ prodErr rx mx ry my :=
    norm_mul_sub_one_sub_add_le' hx hy hX hY
  have h2 : ‖x * y * z - (1 + (X + Y + Z))‖
      ≤ prodErr (prodErr rx mx ry my) (mx + my) rz mz :=
    norm_mul_sub_one_sub_add_le' h1 hz hXY hZ
  exact norm_mul_sub_one_sub_add_le' h2 hw hXYZ hW

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem bottom_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable P.bottom MeasureTheory.volume a b :=
  (P.bottom_admissible).2.1.intervalIntegrable a b

theorem top_intervalIntegrable (T a b : ℝ) :
    IntervalIntegrable (P.top T) MeasureTheory.volume a b :=
  (P.top_admissible T).2.1.intervalIntegrable a b

theorem right_intervalIntegrable (S a b : ℝ) :
    IntervalIntegrable (P.right S) MeasureTheory.volume a b :=
  (P.right_admissible S).2.1.intervalIntegrable a b

theorem left_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable P.left MeasureTheory.volume a b :=
  (P.left_admissible).2.1.intervalIntegrable a b

theorem edge_firstOrder_sum (S T : ℝ) :
    (∫ τ in (0 : ℝ)..T, P.left τ) + (∫ σ in (0 : ℝ)..S, P.top T σ)
      + (-∫ τ in (0 : ℝ)..T, P.right S τ) + (-∫ σ in (0 : ℝ)..S, P.bottom σ)
      = P.firstOrderTerm S T := by
  have h₁ : (∫ σ in (0 : ℝ)..S, (P.A₁ σ T - P.A₁ σ 0))
      = (∫ σ in (0 : ℝ)..S, P.top T σ) - ∫ σ in (0 : ℝ)..S, P.bottom σ :=
    intervalIntegral.integral_sub (P.top_intervalIntegrable T 0 S)
      (P.bottom_intervalIntegrable 0 S)
  have h₂ : (∫ τ in (0 : ℝ)..T, (P.A₂ S τ - P.A₂ 0 τ))
      = (∫ τ in (0 : ℝ)..T, P.right S τ) - ∫ τ in (0 : ℝ)..T, P.left τ :=
    intervalIntegral.integral_sub (P.right_intervalIntegrable S 0 T)
      (P.left_intervalIntegrable 0 T)
  rw [firstOrderTerm, h₁, h₂]
  abel

end PlanarConnection

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem norm_rectangleHolonomy_sub_firstOrder_le [NormedStarGroup 𝔸]
    {S T : ℝ} {gb gr gt gl : ℝ → 𝔸} {r m : ℝ}
    (hlr : ‖star (gl T) - (1 + ∫ τ in (0 : ℝ)..T, P.left τ)‖ ≤ r)
    (htr : ‖star (gt S) - (1 + ∫ σ in (0 : ℝ)..S, P.top T σ)‖ ≤ r)
    (hrr : ‖gr T - (1 + -∫ τ in (0 : ℝ)..T, P.right S τ)‖ ≤ r)
    (hbr : ‖gb S - (1 + -∫ σ in (0 : ℝ)..S, P.bottom σ)‖ ≤ r)
    (hlm : ‖∫ τ in (0 : ℝ)..T, P.left τ‖ ≤ m)
    (htm : ‖∫ σ in (0 : ℝ)..S, P.top T σ‖ ≤ m)
    (hrm : ‖-∫ τ in (0 : ℝ)..T, P.right S τ‖ ≤ m)
    (hbm : ‖-∫ σ in (0 : ℝ)..S, P.bottom σ‖ ≤ m) :
    ‖star (gl T) * star (gt S) * gr T * gb S - (1 + P.firstOrderTerm S T)‖
      ≤ prodErr (prodErr (prodErr r m r m) (m + m) r m) (m + m + m) r m := by
  rw [← P.edge_firstOrder_sum S T]
  exact norm_mul4_sub_one_sub_add_le hlr htr hrr hbr hlm htm hrm hbm

theorem norm_rectangleHolonomy_sub_one_le' [NormedStarGroup 𝔸] {L : ℝ}
    (hL₁ : ∀ σ t t' : ℝ, ‖P.A₁ σ t - P.A₁ σ t'‖ ≤ L * |t - t'|)
    (hL₂ : ∀ s s' τ : ℝ, ‖P.A₂ s τ - P.A₂ s' τ‖ ≤ L * |s - s'|)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    {gb gr gt gl : ℝ → 𝔸} {r m : ℝ}
    (hlr : ‖star (gl T) - (1 + ∫ τ in (0 : ℝ)..T, P.left τ)‖ ≤ r)
    (htr : ‖star (gt S) - (1 + ∫ σ in (0 : ℝ)..S, P.top T σ)‖ ≤ r)
    (hrr : ‖gr T - (1 + -∫ τ in (0 : ℝ)..T, P.right S τ)‖ ≤ r)
    (hbr : ‖gb S - (1 + -∫ σ in (0 : ℝ)..S, P.bottom σ)‖ ≤ r)
    (hlm : ‖∫ τ in (0 : ℝ)..T, P.left τ‖ ≤ m)
    (htm : ‖∫ σ in (0 : ℝ)..S, P.top T σ‖ ≤ m)
    (hrm : ‖-∫ τ in (0 : ℝ)..T, P.right S τ‖ ≤ m)
    (hbm : ‖-∫ σ in (0 : ℝ)..S, P.bottom σ‖ ≤ m) :
    ‖star (gl T) * star (gt S) * gr T * gb S - 1‖
      ≤ (L * T * S + L * S * T)
        + prodErr (prodErr (prodErr r m r m) (m + m) r m) (m + m + m) r m := by
  have hsplit : star (gl T) * star (gt S) * gr T * gb S - 1
      = P.firstOrderTerm S T
        + (star (gl T) * star (gt S) * gr T * gb S - (1 + P.firstOrderTerm S T)) := by
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact P.norm_firstOrderTerm_le hL₁ hL₂ hS hT
  · exact P.norm_rectangleHolonomy_sub_firstOrder_le hlr htr hrr hbr hlm htm hrm hbm

end PlanarConnection

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem norm_edge_integral_le {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ → 𝔸)
    (hf : ∀ t, ‖f t‖ ≤ (P.bd : ℝ)) :
    ‖∫ t in (0 : ℝ)..ε, f t‖ ≤ (P.bd : ℝ) * ε := by
  simpa [abs_of_nonneg hε] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => hf t) (a := (0 : ℝ)) (b := ε)

theorem norm_squareHolonomy_sub_one_le [NormedStarGroup 𝔸] {L ε : ℝ}
    (hL₁ : ∀ σ t t' : ℝ, ‖P.A₁ σ t - P.A₁ σ t'‖ ≤ L * |t - t'|)
    (hL₂ : ∀ s s' τ : ℝ, ‖P.A₂ s τ - P.A₂ s' τ‖ ≤ L * |s - s'|)
    (hε : 0 ≤ ε) {gb gr gt gl : ℝ → 𝔸}
    (hlr : ‖star (gl ε) - (1 + ∫ τ in (0 : ℝ)..ε, P.left τ)‖
      ≤ (P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
    (htr : ‖star (gt ε) - (1 + ∫ σ in (0 : ℝ)..ε, P.top ε σ)‖
      ≤ (P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
    (hrr : ‖gr ε - (1 + -∫ τ in (0 : ℝ)..ε, P.right ε τ)‖
      ≤ (P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
    (hbr : ‖gb ε - (1 + -∫ σ in (0 : ℝ)..ε, P.bottom σ)‖
      ≤ (P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε) :
    ‖star (gl ε) * star (gt ε) * gr ε * gb ε - 1‖
      ≤ (L * ε * ε + L * ε * ε)
        + prodErr
            (prodErr
              (prodErr
                ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
                ((P.bd : ℝ) * ε)
                ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
                ((P.bd : ℝ) * ε))
              ((P.bd : ℝ) * ε + (P.bd : ℝ) * ε)
              ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
              ((P.bd : ℝ) * ε))
            ((P.bd : ℝ) * ε + (P.bd : ℝ) * ε + (P.bd : ℝ) * ε)
            ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
            ((P.bd : ℝ) * ε) := by
  have hbdb : ∀ f : ℝ → 𝔸, (∀ t, ‖f t‖ ≤ (P.bd : ℝ)) →
      ‖∫ t in (0 : ℝ)..ε, f t‖ ≤ (P.bd : ℝ) * ε := fun f hf => P.norm_edge_integral_le hε f hf
  have hb : ∀ σ, ‖P.bottom σ‖ ≤ (P.bd : ℝ) := fun σ => by
    exact_mod_cast (P.bottom_admissible).1 σ
  have ht : ∀ σ, ‖P.top ε σ‖ ≤ (P.bd : ℝ) := fun σ => by
    exact_mod_cast (P.top_admissible ε).1 σ
  have hr : ∀ τ, ‖P.right ε τ‖ ≤ (P.bd : ℝ) := fun τ => by
    exact_mod_cast (P.right_admissible ε).1 τ
  have hl : ∀ τ, ‖P.left τ‖ ≤ (P.bd : ℝ) := fun τ => by
    exact_mod_cast (P.left_admissible).1 τ
  exact P.norm_rectangleHolonomy_sub_one_le' hL₁ hL₂ hε hε hlr htr hrr hbr
    (hbdb _ hl) (hbdb _ ht) (by rw [norm_neg]; exact hbdb _ hr)
    (by rw [norm_neg]; exact hbdb _ hb)

end PlanarConnection

noncomputable def squareBound (C nrm L ε : ℝ) : ℝ :=
  (L * ε * ε + L * ε * ε)
    + prodErr
        (prodErr
          (prodErr (C * (C * (nrm * Real.exp (C * ε)) * ε) * ε) (C * ε)
            (C * (C * (nrm * Real.exp (C * ε)) * ε) * ε) (C * ε))
          (C * ε + C * ε)
          (C * (C * (nrm * Real.exp (C * ε)) * ε) * ε) (C * ε))
        (C * ε + C * ε + C * ε)
        (C * (C * (nrm * Real.exp (C * ε)) * ε) * ε) (C * ε)

@[simp] theorem squareBound_zero (C nrm L : ℝ) : squareBound C nrm L 0 = 0 := by
  simp [squareBound, prodErr]

theorem continuous_squareBound (C nrm L : ℝ) :
    Continuous (squareBound C nrm L) := by
  unfold squareBound prodErr
  fun_prop

theorem tendsto_squareBound_zero (C nrm L : ℝ) :
    Filter.Tendsto (squareBound C nrm L) (nhds 0) (nhds 0) := by
  have h := (continuous_squareBound C nrm L).continuousAt (x := (0 : ℝ))
  rwa [ContinuousAt, squareBound_zero] at h

namespace PlanarConnection

variable (P : PlanarConnection 𝔸)

theorem squareHolonomy_bound_eq (L ε : ℝ) :
    (L * ε * ε + L * ε * ε)
      + prodErr
          (prodErr
            (prodErr
              ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
              ((P.bd : ℝ) * ε)
              ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
              ((P.bd : ℝ) * ε))
            ((P.bd : ℝ) * ε + (P.bd : ℝ) * ε)
            ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
            ((P.bd : ℝ) * ε))
          ((P.bd : ℝ) * ε + (P.bd : ℝ) * ε + (P.bd : ℝ) * ε)
          ((P.bd : ℝ) * ((P.bd : ℝ) * (‖(1 : 𝔸)‖ * Real.exp ((P.bd : ℝ) * ε)) * ε) * ε)
          ((P.bd : ℝ) * ε)
      = squareBound (P.bd : ℝ) ‖(1 : 𝔸)‖ L ε := rfl

end PlanarConnection

theorem prodErr_le_of_le {rA mA rB mB K₁ K₂ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hrA0 : 0 ≤ rA) (hrB0 : 0 ≤ rB) (_hmA0 : 0 ≤ mA) (hmB0 : 0 ≤ mB)
    (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂)
    (hrA : rA ≤ K₁ * ε ^ 2) (hrB : rB ≤ K₁ * ε ^ 2)
    (hmA : mA ≤ K₂ * ε) (hmB : mB ≤ K₂ * ε) :
    prodErr rA mA rB mB ≤ (2 * K₁ + K₂ ^ 2 + 2 * K₁ * K₂ + K₁ ^ 2) * ε ^ 2 := by
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have hcube : ε ^ 3 ≤ ε ^ 2 := by nlinarith
  have hquart : ε ^ 4 ≤ ε ^ 2 := by nlinarith
  have hKe : (0 : ℝ) ≤ K₂ * ε := mul_nonneg hK2 hε0
  have hKe2 : (0 : ℝ) ≤ K₁ * ε ^ 2 := mul_nonneg hK1 hε2
  have h1 : mA * mB ≤ K₂ ^ 2 * ε ^ 2 :=
    calc mA * mB ≤ (K₂ * ε) * (K₂ * ε) := mul_le_mul hmA hmB hmB0 hKe
      _ = K₂ ^ 2 * ε ^ 2 := by ring
  have h2 : mA * rB ≤ K₁ * K₂ * ε ^ 2 :=
    calc mA * rB ≤ (K₂ * ε) * (K₁ * ε ^ 2) := mul_le_mul hmA hrB hrB0 hKe
      _ = (K₁ * K₂) * ε ^ 3 := by ring
      _ ≤ (K₁ * K₂) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hK1 hK2)
  have h3 : rA * mB ≤ K₁ * K₂ * ε ^ 2 :=
    calc rA * mB ≤ (K₁ * ε ^ 2) * (K₂ * ε) := mul_le_mul hrA hmB hmB0 hKe2
      _ = (K₁ * K₂) * ε ^ 3 := by ring
      _ ≤ (K₁ * K₂) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hK1 hK2)
  have h4 : rA * rB ≤ K₁ ^ 2 * ε ^ 2 :=
    calc rA * rB ≤ (K₁ * ε ^ 2) * (K₁ * ε ^ 2) := mul_le_mul hrA hrB hrB0 hKe2
      _ = K₁ ^ 2 * ε ^ 4 := by ring
      _ ≤ K₁ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hquart (sq_nonneg K₁)
  unfold prodErr
  nlinarith

theorem prodErr_le_of_le' {rA mA rB mB KA₁ KA₂ KB₁ KB₂ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hrA0 : 0 ≤ rA) (hrB0 : 0 ≤ rB) (hmB0 : 0 ≤ mB)
    (hKA1 : 0 ≤ KA₁) (hKA2 : 0 ≤ KA₂) (hKB1 : 0 ≤ KB₁) (hKB2 : 0 ≤ KB₂)
    (hrA : rA ≤ KA₁ * ε ^ 2) (hrB : rB ≤ KB₁ * ε ^ 2)
    (hmA : mA ≤ KA₂ * ε) (hmB : mB ≤ KB₂ * ε) (_hmA0 : 0 ≤ mA) :
    prodErr rA mA rB mB ≤ prodErr KA₁ KA₂ KB₁ KB₂ * ε ^ 2 := by
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have hcube : ε ^ 3 ≤ ε ^ 2 := by nlinarith
  have hquart : ε ^ 4 ≤ ε ^ 2 := by nlinarith
  have hA2e : (0 : ℝ) ≤ KA₂ * ε := mul_nonneg hKA2 hε0
  have hA1e : (0 : ℝ) ≤ KA₁ * ε ^ 2 := mul_nonneg hKA1 hε2
  have h1 : mA * mB ≤ KA₂ * KB₂ * ε ^ 2 :=
    calc mA * mB ≤ (KA₂ * ε) * (KB₂ * ε) := mul_le_mul hmA hmB hmB0 hA2e
      _ = KA₂ * KB₂ * ε ^ 2 := by ring
  have h2 : mA * rB ≤ KA₂ * KB₁ * ε ^ 2 :=
    calc mA * rB ≤ (KA₂ * ε) * (KB₁ * ε ^ 2) := mul_le_mul hmA hrB hrB0 hA2e
      _ = (KA₂ * KB₁) * ε ^ 3 := by ring
      _ ≤ (KA₂ * KB₁) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hKA2 hKB1)
  have h3 : rA * mB ≤ KA₁ * KB₂ * ε ^ 2 :=
    calc rA * mB ≤ (KA₁ * ε ^ 2) * (KB₂ * ε) := mul_le_mul hrA hmB hmB0 hA1e
      _ = (KA₁ * KB₂) * ε ^ 3 := by ring
      _ ≤ (KA₁ * KB₂) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hKA1 hKB2)
  have h4 : rA * rB ≤ KA₁ * KB₁ * ε ^ 2 :=
    calc rA * rB ≤ (KA₁ * ε ^ 2) * (KB₁ * ε ^ 2) := mul_le_mul hrA hrB hrB0 hA1e
      _ = (KA₁ * KB₁) * ε ^ 4 := by ring
      _ ≤ (KA₁ * KB₁) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hquart (mul_nonneg hKA1 hKB1)
  unfold prodErr
  nlinarith

theorem prodErr_nonneg {rA mA rB mB : ℝ} (hrA : 0 ≤ rA) (hmA : 0 ≤ mA)
    (hrB : 0 ≤ rB) (hmB : 0 ≤ mB) : 0 ≤ prodErr rA mA rB mB := by
  unfold prodErr; positivity

theorem squareBound_le {C nrm L ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hC : 0 ≤ C) (hnrm : 0 ≤ nrm) (_hL : 0 ≤ L) :
    squareBound C nrm L ε
      ≤ (2 * L
          + prodErr
              (prodErr (prodErr (C ^ 2 * nrm * Real.exp C) C
                  (C ^ 2 * nrm * Real.exp C) C)
                (C + C) (C ^ 2 * nrm * Real.exp C) C)
              (C + C + C) (C ^ 2 * nrm * Real.exp C) C) * ε ^ 2 := by
  set K₁ : ℝ := C ^ 2 * nrm * Real.exp C with hK₁
  set R : ℝ := C * (C * (nrm * Real.exp (C * ε)) * ε) * ε with hR
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have hCe : (0 : ℝ) ≤ C * ε := mul_nonneg hC hε0
  have hK₁0 : (0 : ℝ) ≤ K₁ := by
    rw [hK₁]; exact mul_nonneg (mul_nonneg (sq_nonneg C) hnrm) (Real.exp_pos _).le
  have hR0 : (0 : ℝ) ≤ R := by
    rw [hR]
    exact mul_nonneg (mul_nonneg hC
      (mul_nonneg (mul_nonneg hC (mul_nonneg hnrm (Real.exp_pos _).le)) hε0)) hε0
  have hRle : R ≤ K₁ * ε ^ 2 := by
    have hexp : Real.exp (C * ε) ≤ Real.exp C := Real.exp_le_exp.mpr (by nlinarith)
    have hshape : R = (C ^ 2 * nrm * ε ^ 2) * Real.exp (C * ε) := by rw [hR]; ring
    have hnn : (0 : ℝ) ≤ C ^ 2 * nrm * ε ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg C) hnrm) hε2
    rw [hshape, hK₁]
    calc (C ^ 2 * nrm * ε ^ 2) * Real.exp (C * ε)
        ≤ (C ^ 2 * nrm * ε ^ 2) * Real.exp C := mul_le_mul_of_nonneg_left hexp hnn
      _ = C ^ 2 * nrm * Real.exp C * ε ^ 2 := by ring
  have s1 : prodErr R (C * ε) R (C * ε) ≤ prodErr K₁ C K₁ C * ε ^ 2 :=
    prodErr_le_of_le' hε0 hε1 hR0 hR0 hCe hK₁0 hC hK₁0 hC hRle hRle le_rfl le_rfl hCe
  have s10 : (0 : ℝ) ≤ prodErr R (C * ε) R (C * ε) := prodErr_nonneg hR0 hCe hR0 hCe
  have hK1P : (0 : ℝ) ≤ prodErr K₁ C K₁ C := prodErr_nonneg hK₁0 hC hK₁0 hC
  have hm2 : C * ε + C * ε ≤ (C + C) * ε := le_of_eq (by ring)
  have hm20 : (0 : ℝ) ≤ C * ε + C * ε := add_nonneg hCe hCe
  have s2 : prodErr (prodErr R (C * ε) R (C * ε)) (C * ε + C * ε) R (C * ε)
      ≤ prodErr (prodErr K₁ C K₁ C) (C + C) K₁ C * ε ^ 2 :=
    prodErr_le_of_le' hε0 hε1 s10 hR0 hCe hK1P (add_nonneg hC hC) hK₁0 hC s1 hRle hm2 le_rfl hm20
  have s20 : (0 : ℝ) ≤ prodErr (prodErr R (C * ε) R (C * ε)) (C * ε + C * ε) R (C * ε) :=
    prodErr_nonneg s10 hm20 hR0 hCe
  have hK2P : (0 : ℝ) ≤ prodErr (prodErr K₁ C K₁ C) (C + C) K₁ C :=
    prodErr_nonneg hK1P (add_nonneg hC hC) hK₁0 hC
  have hm3 : C * ε + C * ε + C * ε ≤ (C + C + C) * ε := le_of_eq (by ring)
  have hm30 : (0 : ℝ) ≤ C * ε + C * ε + C * ε := add_nonneg hm20 hCe
  have s3 : prodErr (prodErr (prodErr R (C * ε) R (C * ε)) (C * ε + C * ε) R (C * ε))
        (C * ε + C * ε + C * ε) R (C * ε)
      ≤ prodErr (prodErr (prodErr K₁ C K₁ C) (C + C) K₁ C) (C + C + C) K₁ C * ε ^ 2 :=
    prodErr_le_of_le' hε0 hε1 s20 hR0 hCe hK2P (add_nonneg (add_nonneg hC hC) hC) hK₁0 hC
      s2 hRle hm3 le_rfl hm30
  have hfirst : L * ε * ε + L * ε * ε = 2 * L * ε ^ 2 := by ring
  unfold squareBound
  rw [← hR, hfirst]
  nlinarith [s3]

namespace PlanarConnection

theorem constPlanar_lipschitz_zero (a b : 𝔸) (ha : star a = -a) (hb : star b = -b) :
    (∀ σ t t' : ℝ,
      ‖(constPlanar a b ha hb).A₁ σ t - (constPlanar a b ha hb).A₁ σ t'‖
        ≤ 0 * |t - t'|) ∧
    (∀ s s' τ : ℝ,
      ‖(constPlanar a b ha hb).A₂ s τ - (constPlanar a b ha hb).A₂ s' τ‖
        ≤ 0 * |s - s'|) := by
  constructor <;> intro _ _ _ <;> simp [constPlanar]

theorem constPlanar_firstOrderTerm_via_lipschitz (a b : 𝔸)
    (ha : star a = -a) (hb : star b = -b) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    (constPlanar a b ha hb).firstOrderTerm S T = 0 := by
  obtain ⟨h1, h2⟩ := constPlanar_lipschitz_zero a b ha hb
  have := (constPlanar a b ha hb).norm_firstOrderTerm_le (L := 0) h1 h2 hS hT
  simp only [zero_mul] at this
  exact norm_le_zero_iff.mp (by simpa using this)

end PlanarConnection

theorem quatSquare_side_gt_one : (1 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

theorem quatSquare_exact_but_out_of_range :
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) = -1 ∧ (1 : ℝ) < Real.pi / 2 :=
  ⟨rectHolonomy_quatI_quatJ, quatSquare_side_gt_one⟩

end PlanarConnections

end UnitaryBundleLift
end PhysProof

namespace PhysProof
assert_no_sorry UnitaryBundleLift.matrixLift_mem_unitary_Icc
assert_no_sorry UnitaryBundleLift.exists_solOdeUnitary
assert_no_sorry UnitaryBundleLift.solOdeUnitary_unique_on_window
assert_no_sorry UnitaryBundleLift.exists_bundle_horizontalLift_unitary
assert_no_sorry UnitaryBundleLift.exists_bundle_horizontalLift_unitary_from
assert_no_sorry UnitaryBundleLift.restTransport_mem_unitary
assert_no_sorry UnitaryBundleLift.one_mem_restTransport
assert_no_sorry UnitaryBundleLift.star_mem_restTransport
assert_no_sorry UnitaryBundleLift.mul_mem_restTransport
assert_no_sorry UnitaryBundleLift.restTransportSubgroup
assert_no_sorry UnitaryBundleLift.mem_restTransportSubgroup
assert_no_sorry UnitaryBundleLift.mem_restTransportSubgroup_iff_of_mem_unitary
assert_no_sorry UnitaryBundleLift.restTransport_mem_subgroup
assert_no_sorry UnitaryBundleLift.isTransport_endpoint
assert_no_sorry UnitaryBundleLift.isTransport_of_isRestTransport
assert_no_sorry UnitaryBundleLift.isRestTransport_of_isTransport
assert_no_sorry UnitaryBundleLift.isRestTransport_iff_isTransport
assert_no_sorry UnitaryBundleLift.mem_restTransportSubgroup_iff_isTransport
assert_no_sorry UnitaryBundleLift.transport_mem_restTransportSubgroup
assert_no_sorry UnitaryBundleLift.constI_not_restsAtEnds
assert_no_sorry UnitaryBundleLift.isTransport_exp_neg_I
assert_no_sorry UnitaryBundleLift.exp_neg_I_ne_one
assert_no_sorry UnitaryBundleLift.restIsFree_separation
assert_no_sorry UnitaryBundleLift.isTransport_exp
assert_no_sorry UnitaryBundleLift.exp_mem_restTransportSubgroup
assert_no_sorry UnitaryBundleLift.exp_neg_I_agrees
assert_no_sorry UnitaryBundleLift.isTransport_exp_neg_I_via_general
assert_no_sorry UnitaryBundleLift.transport_joinedIn_unitary
assert_no_sorry UnitaryBundleLift.restTransportSubgroup_le_pathComponent
assert_no_sorry UnitaryBundleLift.isTransport_of_mem_unitary_complex
assert_no_sorry UnitaryBundleLift.restTransportSubgroup_complex_eq_top
assert_no_sorry UnitaryBundleLift.restTransportSubgroup_complex_ne_bot
assert_no_sorry UnitaryBundleLift.closure_expSkew_le_restTransportSubgroup
assert_no_sorry UnitaryBundleLift.isTransport_iff_exists_isTransportOn
assert_no_sorry UnitaryBundleLift.isTransportOn_rescale
assert_no_sorry UnitaryBundleLift.isTransport_iff_isTransportOn_one
assert_no_sorry UnitaryBundleLift.mem_restTransportSubgroup_iff_isTransportOn_one
assert_no_sorry UnitaryBundleLift.isTransport_mul
assert_no_sorry UnitaryBundleLift.isTransport_one
assert_no_sorry UnitaryBundleLift.isTransport_star
assert_no_sorry UnitaryBundleLift.star_smul_eq_neg
assert_no_sorry UnitaryBundleLift.exp_mul_exp_neg
assert_no_sorry UnitaryBundleLift.rectHolonomy_isTransport
assert_no_sorry UnitaryBundleLift.rectHolonomy_eq_one_of_commute
assert_no_sorry UnitaryBundleLift.rectHolonomy_eq_one_of_curvature_zero
assert_no_sorry UnitaryBundleLift.star_quatI
assert_no_sorry UnitaryBundleLift.star_quatJ
assert_no_sorry UnitaryBundleLift.quatI_not_commute_quatJ
assert_no_sorry UnitaryBundleLift.quat_curvature_ne_zero
assert_no_sorry UnitaryBundleLift.norm_quatI
assert_no_sorry UnitaryBundleLift.norm_quatJ
assert_no_sorry UnitaryBundleLift.exp_quarter_turn
assert_no_sorry UnitaryBundleLift.exp_neg_quarter_turn
assert_no_sorry UnitaryBundleLift.rectHolonomy_quatI_quatJ
assert_no_sorry UnitaryBundleLift.rectHolonomy_quatI_quatJ_ne_one
assert_no_sorry UnitaryBundleLift.quat_nonflat_separation
assert_no_sorry UnitaryBundleLift.exp_axis_angle
assert_no_sorry UnitaryBundleLift.normSq_split
assert_no_sorry UnitaryBundleLift.isTransport_of_mem_unitary_quaternion
assert_no_sorry UnitaryBundleLift.restTransportSubgroup_quaternion_eq_top
assert_no_sorry UnitaryBundleLift.quatI_mem_unitary
assert_no_sorry UnitaryBundleLift.quatJ_mem_unitary
assert_no_sorry UnitaryBundleLift.restTransportSubgroup_quaternion_noncommutative
assert_no_sorry UnitaryBundleLift.exists_transport_of_coefficient
assert_no_sorry UnitaryBundleLift.transport_unique
assert_no_sorry UnitaryBundleLift.transport_const_eq_exp
assert_no_sorry UnitaryBundleLift.star_exp_of_skew
assert_no_sorry UnitaryBundleLift.rectHolonomy_eq_edge_composite
assert_no_sorry UnitaryBundleLift.PlanarConnection
assert_no_sorry UnitaryBundleLift.PlanarConnection.bottom
assert_no_sorry UnitaryBundleLift.PlanarConnection.right
assert_no_sorry UnitaryBundleLift.PlanarConnection.top
assert_no_sorry UnitaryBundleLift.PlanarConnection.left
assert_no_sorry UnitaryBundleLift.PlanarConnection.bottom_admissible
assert_no_sorry UnitaryBundleLift.PlanarConnection.right_admissible
assert_no_sorry UnitaryBundleLift.PlanarConnection.top_admissible
assert_no_sorry UnitaryBundleLift.PlanarConnection.left_admissible
assert_no_sorry UnitaryBundleLift.PlanarConnection.exists_rectangleHolonomy
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_well_defined
assert_no_sorry UnitaryBundleLift.PlanarConnection.constPlanar
assert_no_sorry UnitaryBundleLift.PlanarConnection.constPlanar_rectangleHolonomy
assert_no_sorry UnitaryBundleLift.transport_zero_eq_one
assert_no_sorry UnitaryBundleLift.isTransport_mem_unitary
assert_no_sorry UnitaryBundleLift.PlanarConnection.edge_lift_mem_unitary
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_width_zero
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_height_zero
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_second_component_zero
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_reverse
assert_no_sorry UnitaryBundleLift.PlanarConnection.rectangleHolonomy_mul_reverse
assert_no_sorry UnitaryBundleLift.holonomySet
assert_no_sorry UnitaryBundleLift.closure_holonomySet_le
assert_no_sorry UnitaryBundleLift.hasDerivWithinAt_exp_neg_smul
assert_no_sorry UnitaryBundleLift.rectHolonomy_mem_holonomySet
assert_no_sorry UnitaryBundleLift.quaternion_holonomySet_ne_one
assert_no_sorry UnitaryBundleLift.norm_transport_sub_one_le
assert_no_sorry UnitaryBundleLift.norm_transport_sub_one_le'
assert_no_sorry UnitaryBundleLift.norm_mul_sub_one_le
assert_no_sorry UnitaryBundleLift.transport_zero_window
assert_no_sorry UnitaryBundleLift.norm_transport_le_exp
assert_no_sorry UnitaryBundleLift.norm_transport_sub_one_le_of_coefficient
assert_no_sorry UnitaryBundleLift.norm_mul4_sub_one_le
assert_no_sorry UnitaryBundleLift.transport_integral_form
assert_no_sorry UnitaryBundleLift.norm_transport_sub_first_order_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.firstOrderTerm
assert_no_sorry UnitaryBundleLift.PlanarConnection.norm_firstOrderTerm_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.constPlanar_firstOrderTerm
assert_no_sorry UnitaryBundleLift.star_intervalIntegral
assert_no_sorry UnitaryBundleLift.norm_star_transport_sub_first_order_le
assert_no_sorry UnitaryBundleLift.norm_mul_sub_one_sub_add_le
assert_no_sorry UnitaryBundleLift.norm_mul_sub_one_sub_add_le'
assert_no_sorry UnitaryBundleLift.norm_mul4_sub_one_sub_add_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.bottom_intervalIntegrable
assert_no_sorry UnitaryBundleLift.PlanarConnection.top_intervalIntegrable
assert_no_sorry UnitaryBundleLift.PlanarConnection.right_intervalIntegrable
assert_no_sorry UnitaryBundleLift.PlanarConnection.left_intervalIntegrable
assert_no_sorry UnitaryBundleLift.PlanarConnection.edge_firstOrder_sum
assert_no_sorry UnitaryBundleLift.PlanarConnection.norm_rectangleHolonomy_sub_firstOrder_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.norm_rectangleHolonomy_sub_one_le'
assert_no_sorry UnitaryBundleLift.PlanarConnection.norm_edge_integral_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.norm_squareHolonomy_sub_one_le
assert_no_sorry UnitaryBundleLift.squareBound_zero
assert_no_sorry UnitaryBundleLift.continuous_squareBound
assert_no_sorry UnitaryBundleLift.tendsto_squareBound_zero
assert_no_sorry UnitaryBundleLift.prodErr_le_of_le
assert_no_sorry UnitaryBundleLift.prodErr_le_of_le'
assert_no_sorry UnitaryBundleLift.prodErr_nonneg
assert_no_sorry UnitaryBundleLift.squareBound_le
assert_no_sorry UnitaryBundleLift.PlanarConnection.constPlanar_lipschitz_zero
assert_no_sorry UnitaryBundleLift.PlanarConnection.constPlanar_firstOrderTerm_via_lipschitz
assert_no_sorry UnitaryBundleLift.quatSquare_side_gt_one
assert_no_sorry UnitaryBundleLift.quatSquare_exact_but_out_of_range
assert_no_sorry UnitaryBundleLift.PlanarConnection.squareHolonomy_bound_eq
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_pure_kernel matrixLift_mem_unitary_Icc
assert_pure_kernel exists_solOdeUnitary
assert_pure_kernel solOdeUnitary_unique_on_window
assert_pure_kernel exists_bundle_horizontalLift_unitary
assert_pure_kernel exists_bundle_horizontalLift_unitary_from
assert_pure_kernel restTransport_mem_unitary
assert_pure_kernel one_mem_restTransport
assert_pure_kernel star_mem_restTransport
assert_pure_kernel mul_mem_restTransport
assert_pure_kernel restTransportSubgroup
assert_pure_kernel mem_restTransportSubgroup
assert_pure_kernel mem_restTransportSubgroup_iff_of_mem_unitary
assert_pure_kernel restTransport_mem_subgroup
assert_pure_kernel IsTransport
assert_pure_kernel isTransport_endpoint
assert_pure_kernel isTransport_of_isRestTransport
assert_pure_kernel isRestTransport_of_isTransport
assert_pure_kernel isRestTransport_iff_isTransport
assert_pure_kernel mem_restTransportSubgroup_iff_isTransport
assert_pure_kernel transport_mem_restTransportSubgroup
assert_pure_kernel constI_not_restsAtEnds
assert_pure_kernel isTransport_exp_neg_I
assert_pure_kernel exp_neg_I_ne_one
assert_pure_kernel restIsFree_separation
assert_pure_kernel isTransport_exp
assert_pure_kernel exp_mem_restTransportSubgroup
assert_pure_kernel exp_neg_I_agrees
assert_pure_kernel isTransport_exp_neg_I_via_general
assert_pure_kernel transport_joinedIn_unitary
assert_pure_kernel restTransportSubgroup_le_pathComponent
assert_pure_kernel isTransport_of_mem_unitary_complex
assert_pure_kernel restTransportSubgroup_complex_eq_top
assert_pure_kernel restTransportSubgroup_complex_ne_bot
assert_pure_kernel expSkewSet
assert_pure_kernel closure_expSkew_le_restTransportSubgroup
assert_pure_kernel IsTransportOn
assert_pure_kernel isTransport_iff_exists_isTransportOn
assert_pure_kernel isTransportOn_rescale
assert_pure_kernel isTransport_iff_isTransportOn_one
assert_pure_kernel mem_restTransportSubgroup_iff_isTransportOn_one
assert_pure_kernel isTransport_mul
assert_pure_kernel isTransport_one
assert_pure_kernel isTransport_star
assert_pure_kernel star_smul_eq_neg
assert_pure_kernel exp_mul_exp_neg
assert_pure_kernel rectHolonomy
assert_pure_kernel rectHolonomy_isTransport
assert_pure_kernel rectHolonomy_eq_one_of_commute
assert_pure_kernel rectHolonomy_eq_one_of_curvature_zero
assert_pure_kernel quatI
assert_pure_kernel quatJ
assert_pure_kernel star_quatI
assert_pure_kernel star_quatJ
assert_pure_kernel quatI_not_commute_quatJ
assert_pure_kernel quat_curvature_ne_zero
assert_pure_kernel norm_quatI
assert_pure_kernel norm_quatJ
assert_pure_kernel exp_quarter_turn
assert_pure_kernel exp_neg_quarter_turn
assert_pure_kernel rectHolonomy_quatI_quatJ
assert_pure_kernel rectHolonomy_quatI_quatJ_ne_one
assert_pure_kernel quat_nonflat_separation
assert_pure_kernel exp_axis_angle
assert_pure_kernel normSq_split
assert_pure_kernel isTransport_of_mem_unitary_quaternion
assert_pure_kernel restTransportSubgroup_quaternion_eq_top
assert_pure_kernel quatI_mem_unitary
assert_pure_kernel quatJ_mem_unitary
assert_pure_kernel restTransportSubgroup_quaternion_noncommutative
assert_pure_kernel exists_transport_of_coefficient
assert_pure_kernel transport_unique
assert_pure_kernel transport_const_eq_exp
assert_pure_kernel star_exp_of_skew
assert_pure_kernel rectHolonomy_eq_edge_composite
assert_pure_kernel PlanarConnection
assert_pure_kernel PlanarConnection.bottom
assert_pure_kernel PlanarConnection.right
assert_pure_kernel PlanarConnection.top
assert_pure_kernel PlanarConnection.left
assert_pure_kernel PlanarConnection.bottom_admissible
assert_pure_kernel PlanarConnection.right_admissible
assert_pure_kernel PlanarConnection.top_admissible
assert_pure_kernel PlanarConnection.left_admissible
assert_pure_kernel PlanarConnection.exists_rectangleHolonomy
assert_pure_kernel PlanarConnection.rectangleHolonomy_well_defined
assert_pure_kernel PlanarConnection.constPlanar
assert_pure_kernel PlanarConnection.constPlanar_rectangleHolonomy
assert_pure_kernel transport_zero_eq_one
assert_pure_kernel isTransport_mem_unitary
assert_pure_kernel PlanarConnection.edge_lift_mem_unitary
assert_pure_kernel PlanarConnection.rectangleHolonomy_width_zero
assert_pure_kernel PlanarConnection.rectangleHolonomy_height_zero
assert_pure_kernel PlanarConnection.rectangleHolonomy_second_component_zero
assert_pure_kernel PlanarConnection.rectangleHolonomy_reverse
assert_pure_kernel PlanarConnection.rectangleHolonomy_mul_reverse
assert_pure_kernel holonomySet
assert_pure_kernel closure_holonomySet_le
assert_pure_kernel hasDerivWithinAt_exp_neg_smul
assert_pure_kernel rectHolonomy_mem_holonomySet
assert_pure_kernel quaternion_holonomySet_ne_one
assert_pure_kernel norm_transport_sub_one_le
assert_pure_kernel norm_transport_sub_one_le'
assert_pure_kernel norm_mul_sub_one_le
assert_pure_kernel transport_zero_window
assert_pure_kernel norm_transport_le_exp
assert_pure_kernel norm_transport_sub_one_le_of_coefficient
assert_pure_kernel norm_mul4_sub_one_le
assert_pure_kernel transport_integral_form
assert_pure_kernel norm_transport_sub_first_order_le
assert_pure_kernel PlanarConnection.firstOrderTerm
assert_pure_kernel PlanarConnection.norm_firstOrderTerm_le
assert_pure_kernel PlanarConnection.constPlanar_firstOrderTerm
assert_pure_kernel star_intervalIntegral
assert_pure_kernel norm_star_transport_sub_first_order_le
assert_pure_kernel norm_mul_sub_one_sub_add_le
assert_pure_kernel prodErr
assert_pure_kernel norm_mul_sub_one_sub_add_le'
assert_pure_kernel norm_mul4_sub_one_sub_add_le
assert_pure_kernel PlanarConnection.bottom_intervalIntegrable
assert_pure_kernel PlanarConnection.top_intervalIntegrable
assert_pure_kernel PlanarConnection.right_intervalIntegrable
assert_pure_kernel PlanarConnection.left_intervalIntegrable
assert_pure_kernel PlanarConnection.edge_firstOrder_sum
assert_pure_kernel PlanarConnection.norm_rectangleHolonomy_sub_firstOrder_le
assert_pure_kernel PlanarConnection.norm_rectangleHolonomy_sub_one_le'
assert_pure_kernel PlanarConnection.norm_edge_integral_le
assert_pure_kernel PlanarConnection.norm_squareHolonomy_sub_one_le
assert_pure_kernel squareBound
assert_pure_kernel squareBound_zero
assert_pure_kernel continuous_squareBound
assert_pure_kernel tendsto_squareBound_zero
assert_pure_kernel prodErr_le_of_le
assert_pure_kernel prodErr_le_of_le'
assert_pure_kernel prodErr_nonneg
assert_pure_kernel squareBound_le
assert_pure_kernel PlanarConnection.constPlanar_lipschitz_zero
assert_pure_kernel PlanarConnection.constPlanar_firstOrderTerm_via_lipschitz
assert_pure_kernel quatSquare_side_gt_one
assert_pure_kernel quatSquare_exact_but_out_of_range
assert_pure_kernel PlanarConnection.squareHolonomy_bound_eq
end PhysProof.UnitaryBundleLift
