import PhysProof.Geometry.FiberBundle.LocalTriviality
import PhysProof.Geometry.FiberBundle.HorizontalLiftPicard
import Mathlib.Util.AssertNoSorry

/-! Cross-Chart Equivariant Patching — Transport-then-splice assembly of chart-local horizontal lifts across patch boundaries, with seam agreement in the total space. -/

namespace PhysProof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P] [MulAction G P]
variable {M : Type*} [TopologicalSpace M]

theorem PrincipalBundle.smul_left_cancel (PB : PrincipalBundle G P M) {a b : G} {q : P}
    (h : a • q = b • q) : a = b := by
  have h1 : (b⁻¹ * a) • q = q := by
    rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have h2 := PB.action_free q _ h1
  have h3 : b * (b⁻¹ * a) = b * 1 := by rw [h2]
  simpa [← mul_assoc] using h3

namespace PrincipalBundle.LocalTrivialization

variable {PB : PrincipalBundle G P M} {U U₁ U₂ U₃ : Set M}

def chartPoint (e : PB.LocalTrivialization U) (c : G) (x : M) : P := c • e.sect x

@[simp]
theorem chartPoint_def (e : PB.LocalTrivialization U) (c : G) (x : M) :
    chartPoint e c x = c • e.sect x := rfl

@[simp]
theorem coord_chartPoint (e : PB.LocalTrivialization U) (c : G) {x : M} (hx : x ∈ U) :
    e.coord (chartPoint e c x) = c := by
  rw [chartPoint, e.coord_smul c (by rw [e.proj_sect hx]; exact hx), e.coord_sect hx,
    mul_one]

@[simp]
theorem proj_chartPoint (e : PB.LocalTrivialization U) (c : G) {x : M} (hx : x ∈ U) :
    PB.proj (chartPoint e c x) = x := by
  rw [chartPoint, PB.action_preserves_fiber, e.proj_sect hx]

theorem chartPoint_coord (e : PB.LocalTrivialization U) {p : P} (hp : PB.proj p ∈ U) :
    chartPoint e (e.coord p) (PB.proj p) = p := e.smul_sect hp

theorem chartPoint_eq_iff (e₁ : PB.LocalTrivialization U₁) (e₂ : PB.LocalTrivialization U₂)
    {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) (c₁ c₂ : G) :
    chartPoint e₁ c₁ x = chartPoint e₂ c₂ x ↔ c₂ = c₁ * transition e₁ e₂ x := by
  have hsect := sect_eq_transition_smul e₁ e₂ h₁ h₂
  constructor
  · intro h
    rw [chartPoint, chartPoint, hsect, ← mul_smul] at h
    exact (PB.smul_left_cancel h).symm
  · intro h
    rw [chartPoint, chartPoint, h, hsect, ← mul_smul]

theorem chartPoint_transport (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) (c : G) :
    chartPoint e₁ c x = chartPoint e₂ (c * transition e₁ e₂ x) x :=
  (chartPoint_eq_iff e₁ e₂ h₁ h₂ c _).mpr rfl

theorem transport_trans (e₁ : PB.LocalTrivialization U₁) (e₂ : PB.LocalTrivialization U₂)
    (e₃ : PB.LocalTrivialization U₃) {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) (h₃ : x ∈ U₃)
    (c : G) :
    c * transition e₁ e₂ x * transition e₂ e₃ x = c * transition e₁ e₃ x := by
  rw [mul_assoc, transition_cocycle e₁ e₂ e₃ h₁ h₂ h₃]

@[simp]
theorem chartPoint_transport_self (e : PB.LocalTrivialization U) {x : M} (hx : x ∈ U)
    (c : G) : c * transition e e x = c := by
  rw [transition_self e hx, mul_one]

end PrincipalBundle.LocalTrivialization

namespace LocallyTrivialPrincipalBundle

variable {ι : Type*} (LTB : LocallyTrivialPrincipalBundle G P M ι)

theorem exists_transported_family
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} (Sol : ι → ℝ → ℝ → (ℝ → G) → Prop) (c₀ : G)
    (hsolve : ∀ (i : ι) (lo hi : ℝ) (a : G), ∃ c : ℝ → G, c lo = a ∧ Sol i lo hi c) :
    ∃ c : ℕ → ℝ → G,
      c 0 (t 0) = c₀ ∧
      (∀ n, Sol (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, c (n + 1) (t (n + 1))
        = c n (t (n + 1)) * LTB.transition (idx n) (idx (n + 1)) (γ (t (n + 1)))) := by
  classical
  choose f hf_init hf_sol using hsolve
  refine ⟨fun n => Nat.rec (motive := fun _ => ℝ → G)
      (f (idx 0) (t 0) (t 1) c₀)
      (fun k prev => f (idx (k + 1)) (t (k + 1)) (t (k + 1 + 1))
        (prev (t (k + 1)) * LTB.transition (idx k) (idx (k + 1)) (γ (t (k + 1))))) n,
    ?_, ?_, ?_⟩
  · exact hf_init (idx 0) (t 0) (t 1) c₀
  · intro n
    cases n with
    | zero => exact hf_sol (idx 0) (t 0) (t 1) c₀
    | succ k => exact hf_sol (idx (k + 1)) (t (k + 1)) (t (k + 1 + 1)) _
  · intro n
    exact hf_init (idx (n + 1)) (t (n + 1)) (t (n + 1 + 1)) _

theorem chartPoint_seam_agree
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} {c : ℕ → ℝ → G}
    (htmono : Monotone t)
    (hwin : ∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n))
    (htrans : ∀ n, c (n + 1) (t (n + 1))
      = c n (t (n + 1)) * LTB.transition (idx n) (idx (n + 1)) (γ (t (n + 1))))
    (n : ℕ) :
    PrincipalBundle.LocalTrivialization.chartPoint
        (LTB.triv (idx n)) (c n (t (n + 1))) (γ (t (n + 1)))
      = PrincipalBundle.LocalTrivialization.chartPoint
        (LTB.triv (idx (n + 1))) (c (n + 1) (t (n + 1))) (γ (t (n + 1))) := by
  obtain ⟨hmem₁, hmem₂⟩ := LTB.seam_mem_overlap htmono hwin n
  exact (PrincipalBundle.LocalTrivialization.chartPoint_eq_iff _ _ hmem₁ hmem₂ _ _).mpr
    (htrans n)

theorem exists_crossChart_lift_family {γ : ℝ → M} (hγ : Continuous γ)
    (Sol : ι → ℝ → ℝ → (ℝ → G) → Prop) (c₀ : G)
    (hsolve : ∀ (i : ι) (lo hi : ℝ) (a : G), ∃ c : ℝ → G, c lo = a ∧ Sol i lo hi c) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → G),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
      c 0 (t 0) = c₀ ∧
      (∀ n, Sol (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, PrincipalBundle.LocalTrivialization.chartPoint
              (LTB.triv (idx n)) (c n (t (n + 1))) (γ (t (n + 1)))
            = PrincipalBundle.LocalTrivialization.chartPoint
              (LTB.triv (idx (n + 1))) (c (n + 1) (t (n + 1))) (γ (t (n + 1)))) := by
  obtain ⟨t, idx, ht0, htmono, hN, -, hwin⟩ := LTB.exists_subdivision_along_path γ hγ
  obtain ⟨c, hc0, hcsol, hctrans⟩ :=
    LTB.exists_transported_family (γ := γ) (t := t) (idx := idx) Sol c₀ hsolve
  exact ⟨t, idx, c, ht0, htmono, hN, hwin, hc0, hcsol,
    LTB.chartPoint_seam_agree htmono hwin hctrans⟩

end LocallyTrivialPrincipalBundle

namespace CrossChart

variable {α : Type*}

theorem exists_window_index {t : ℕ → ℝ} (hmono : Monotone t) {s : ℝ} :
    ∀ N : ℕ, t 0 ≤ s → s ≤ t N → ∃ n, s ∈ Set.Icc (t n) (t (n + 1)) := by
  intro N
  induction N with
  | zero =>
      intro h0 hN
      have hs : s = t 0 := le_antisymm hN h0
      exact ⟨0, ⟨h0, by rw [hs]; exact hmono (Nat.zero_le 1)⟩⟩
  | succ n ih =>
      intro h0 hN
      by_cases h : s ≤ t n
      · exact ih h0 h
      · exact ⟨n, ⟨le_of_lt (not_le.mp h), hN⟩⟩

theorem window_agree {t : ℕ → ℝ} (hmono : Monotone t) (F : ℕ → ℝ → α)
    (hseam : ∀ k, F k (t (k + 1)) = F (k + 1) (t (k + 1))) {s : ℝ} :
    ∀ (n m : ℕ), m ≤ n → s ∈ Set.Icc (t m) (t (m + 1)) →
      s ∈ Set.Icc (t n) (t (n + 1)) → F m s = F n s := by
  intro n
  induction n with
  | zero => intro m hm _ _; rw [Nat.le_zero.mp hm]
  | succ n ih =>
      intro m hm hwm hwn
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
        have h1 : t (m + 1) ≤ t (n + 1) := hmono (Nat.succ_le_succ hmn)
        have hs2 : s = t (n + 1) := le_antisymm (le_trans hwm.2 h1) hwn.1
        have hwn' : s ∈ Set.Icc (t n) (t (n + 1)) :=
          ⟨by rw [hs2]; exact hmono (Nat.le_succ n), by rw [hs2]⟩
        rw [ih m hmn hwm hwn', hs2, hseam n]
      · rw [le_antisymm hm hge]

theorem exists_assembled {t : ℕ → ℝ} (hmono : Monotone t) (F : ℕ → ℝ → α)
    (hseam : ∀ k, F k (t (k + 1)) = F (k + 1) (t (k + 1))) :
    ∃ p : ℝ → α, ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (t n) (t (n + 1)) → p s = F n s := by
  classical
  refine ⟨fun s => F (Classical.epsilon (fun k => s ∈ Set.Icc (t k) (t (k + 1)))) s, ?_⟩
  intro n s hs
  show F (Classical.epsilon (fun k => s ∈ Set.Icc (t k) (t (k + 1)))) s = F n s
  have hex : ∃ k, s ∈ Set.Icc (t k) (t (k + 1)) := ⟨n, hs⟩
  have hspec := Classical.epsilon_spec hex
  set m := Classical.epsilon (fun k => s ∈ Set.Icc (t k) (t (k + 1))) with hm
  rcases le_total m n with h | h
  · exact window_agree hmono F hseam n m h hspec hs
  · exact (window_agree hmono F hseam m n h hs hspec).symm

end CrossChart

namespace LocallyTrivialPrincipalBundle

variable {ι : Type*} (LTB : LocallyTrivialPrincipalBundle G P M ι)

theorem exists_crossChart_pointCurve {γ : ℝ → M} (hγ : Continuous γ)
    (Sol : ι → ℝ → ℝ → (ℝ → G) → Prop) (c₀ : G)
    (hsolve : ∀ (i : ι) (lo hi : ℝ) (a : G), ∃ c : ℝ → G, c lo = a ∧ Sol i lo hi c) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → G) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      c 0 (t 0) = c₀ ∧
      (∀ n, Sol (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) := by
  classical
  obtain ⟨t, idx, ht0, htmono, ⟨N, hN⟩, -, hwin⟩ := LTB.exists_subdivision_along_path γ hγ
  obtain ⟨c, hc0, hcsol, hctrans⟩ :=
    LTB.exists_transported_family (γ := γ) (t := t) (idx := idx) Sol c₀ hsolve
  set F : ℕ → ℝ → P := fun n s =>
    PrincipalBundle.LocalTrivialization.chartPoint (LTB.triv (idx n)) (c n s) (γ s) with hF
  have hseam : ∀ k, F k (t (k + 1)) = F (k + 1) (t (k + 1)) :=
    fun k => LTB.chartPoint_seam_agree htmono hwin hctrans k
  obtain ⟨p, hp⟩ := CrossChart.exists_assembled htmono F hseam
  refine ⟨t, idx, c, p, ht0, htmono, ⟨N, hN⟩, hc0, hcsol, hp, ?_⟩
  intro s hs
  have hle : t 0 ≤ s := by rw [ht0]; exact hs.1
  have hge : s ≤ t N := by rw [hN N le_rfl]; exact hs.2
  obtain ⟨n, hn⟩ := CrossChart.exists_window_index htmono N hle hge
  rw [hp n s hn]
  exact PrincipalBundle.LocalTrivialization.proj_chartPoint _ _ (hwin n s hn)

theorem exists_crossChart_pointCurve_from {γ : ℝ → M} (hγ : Continuous γ)
    (Sol : ι → ℝ → ℝ → (ℝ → G) → Prop) (p₀ : P) (hp₀ : LTB.proj p₀ = γ 0)
    (hsolve : ∀ (i : ι) (lo hi : ℝ) (a : G), ∃ c : ℝ → G, c lo = a ∧ Sol i lo hi c) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → G) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      p 0 = p₀ ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
      (∀ n, Sol (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) := by
  classical
  obtain ⟨t, idx, ht0, htmono, ⟨N, hN⟩, -, hwin⟩ := LTB.exists_subdivision_along_path γ hγ
  obtain ⟨c, hc0, hcsol, hctrans⟩ :=
    LTB.exists_transported_family (γ := γ) (t := t) (idx := idx) Sol
      ((LTB.triv (idx 0)).coord p₀) hsolve
  set F : ℕ → ℝ → P := fun n s =>
    PrincipalBundle.LocalTrivialization.chartPoint (LTB.triv (idx n)) (c n s) (γ s) with hF
  have hseam : ∀ k, F k (t (k + 1)) = F (k + 1) (t (k + 1)) :=
    fun k => LTB.chartPoint_seam_agree htmono hwin hctrans k
  obtain ⟨p, hp⟩ := CrossChart.exists_assembled htmono F hseam
  have h0win : (0 : ℝ) ∈ Set.Icc (t 0) (t 1) := by
    constructor
    · exact le_of_eq ht0
    · rw [← ht0]; exact htmono (Nat.zero_le 1)
  have hp0 : p 0 = p₀ := by
    have hmem : γ 0 ∈ LTB.baseSet (idx 0) := hwin 0 0 h0win
    have h1 : p 0 = PrincipalBundle.LocalTrivialization.chartPoint
        (LTB.triv (idx 0)) (c 0 0) (γ 0) := hp 0 0 h0win
    have hc00 : c 0 0 = (LTB.triv (idx 0)).coord p₀ := by rw [← ht0]; exact hc0
    rw [h1, hc00, ← hp₀]
    exact PrincipalBundle.LocalTrivialization.chartPoint_coord _ (by rw [hp₀]; exact hmem)
  refine ⟨t, idx, c, p, ht0, htmono, ⟨N, hN⟩, hp0, hwin, hcsol, hp, ?_⟩
  intro s hs
  have hle : t 0 ≤ s := by rw [ht0]; exact hs.1
  have hge : s ≤ t N := by rw [hN N le_rfl]; exact hs.2
  obtain ⟨n, hn⟩ := CrossChart.exists_window_index htmono N hle hge
  rw [hp n s hn]
  exact PrincipalBundle.LocalTrivialization.proj_chartPoint _ _ (hwin n s hn)

end LocallyTrivialPrincipalBundle

theorem trivial_Sol_still_satisfies {ι : Type*} (LTB : LocallyTrivialPrincipalBundle G P M ι)
    {γ : ℝ → M} (hγ : Continuous γ) (c₀ : G) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → G) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      c 0 (t 0) = c₀ ∧
      (∀ _n : ℕ, True) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) :=
  LTB.exists_crossChart_pointCurve hγ (fun _ _ _ _ => True) c₀
    (fun _ lo _ a => ⟨fun _ => a, rfl, trivial⟩)

assert_no_sorry PrincipalBundle.smul_left_cancel
assert_no_sorry PrincipalBundle.LocalTrivialization.coord_chartPoint
assert_no_sorry PrincipalBundle.LocalTrivialization.proj_chartPoint
assert_no_sorry PrincipalBundle.LocalTrivialization.chartPoint_coord
assert_no_sorry PrincipalBundle.LocalTrivialization.chartPoint_eq_iff
assert_no_sorry PrincipalBundle.LocalTrivialization.chartPoint_transport
assert_no_sorry PrincipalBundle.LocalTrivialization.transport_trans
assert_no_sorry LocallyTrivialPrincipalBundle.exists_transported_family
assert_no_sorry LocallyTrivialPrincipalBundle.chartPoint_seam_agree
assert_no_sorry LocallyTrivialPrincipalBundle.exists_crossChart_lift_family
assert_no_sorry CrossChart.exists_window_index
assert_no_sorry CrossChart.window_agree
assert_no_sorry CrossChart.exists_assembled
assert_no_sorry LocallyTrivialPrincipalBundle.exists_crossChart_pointCurve
assert_no_sorry LocallyTrivialPrincipalBundle.exists_crossChart_pointCurve_from
assert_no_sorry trivial_Sol_still_satisfies

namespace CrossChartWitness

open PrincipalBundle.LocalTrivialization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

scoped instance : MulAction G (ℝ × G) where
  smul g p := (p.1, g * p.2)
  one_smul p := by
    show ((p.1, 1 * p.2) : ℝ × G) = p
    simp
  mul_smul g₁ g₂ p := by
    show ((p.1, g₁ * g₂ * p.2) : ℝ × G) = (p.1, g₁ * (g₂ * p.2))
    simp [mul_assoc]

def trivBundle : PrincipalBundle G (ℝ × G) ℝ where
  proj := Prod.fst
  proj_continuous := continuous_fst
  proj_surjective := fun x => ⟨(x, 1), rfl⟩
  action_continuous := by
    show Continuous fun gp : G × (ℝ × G) => ((gp.2.1, gp.1 * gp.2.2) : ℝ × G)
    exact continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd)
  action_preserves_fiber := fun _ _ => rfl
  action_free := fun p g hg => by
    have h2 : g * p.2 = p.2 := congrArg Prod.snd hg
    have h3 : g * p.2 = 1 * p.2 := by rw [h2, one_mul]
    exact mul_right_cancel h3
  action_transitive := fun p q hpq => ⟨q.2 * p.2⁻¹, by
    have h1 : p.1 = q.1 := hpq
    show ((p.1, q.2 * p.2⁻¹ * p.2) : ℝ × G) = q
    rw [inv_mul_cancel_right, h1]⟩
  division_continuous := ⟨fun pq => pq.2.2 * pq.1.2⁻¹,
    (continuous_snd.snd.mul continuous_fst.snd.inv).continuousOn, fun p q hpq => by
      have h1 : p.1 = q.1 := hpq
      change ((p.1, q.2 * p.2⁻¹ * p.2) : ℝ × G) = q
      rw [inv_mul_cancel_right, h1]⟩

def twistChart (h : G) (U : Set ℝ) (hU : IsOpen U) :
    (trivBundle (G := G)).LocalTrivialization U where
  toFun p := (p.1, p.2 * h⁻¹)
  invFun q := (q.1, q.2 * h)
  open_baseSet := hU
  proj_toFun := fun _ _ => rfl
  proj_invFun := fun _ _ _ => rfl
  left_inv := fun p _ => by simp
  right_inv := fun _ _ _ => by simp
  continuousOn_toFun :=
    (continuous_fst.prodMk (continuous_snd.mul continuous_const)).continuousOn
  continuousOn_invFun :=
    (continuous_fst.prodMk (continuous_snd.mul continuous_const)).continuousOn
  equivariant := fun g p _ => by
    show ((p.1, g * p.2 * h⁻¹) : ℝ × G) = (p.1, g * (p.2 * h⁻¹))
    simp [mul_assoc]

def bs : Bool → Set ℝ
  | false => Set.Iio 1
  | true => Set.Ioi 0

theorem bs_open : ∀ b, IsOpen (bs b)
  | false => isOpen_Iio
  | true => isOpen_Ioi

def charts (h : G) : ∀ b, (trivBundle (G := G)).LocalTrivialization (bs b)
  | false => twistChart 1 (bs false) (bs_open false)
  | true => twistChart h (bs true) (bs_open true)

def twoPatch (h : G) : LocallyTrivialPrincipalBundle G (ℝ × G) ℝ Bool where
  toPrincipalBundle := trivBundle
  baseSet := bs
  open_baseSet := bs_open
  cover := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x < 1
    · exact ⟨false, hx⟩
    · exact ⟨true, lt_of_lt_of_le zero_lt_one (not_lt.mp hx)⟩
  triv := charts h

theorem patches_differ (h : G) :
    (twoPatch h).baseSet false ≠ (twoPatch h).baseSet true := by
  intro hcontra
  have h2 : (2 : ℝ) ∈ bs false := by
    rw [show bs false = bs true from hcontra]
    show (2 : ℝ) ∈ Set.Ioi (0 : ℝ)
    norm_num
  have hlt : (2 : ℝ) < 1 := h2
  norm_num at hlt

theorem half_mem_overlap (h : G) :
    (1 / 2 : ℝ) ∈ (twoPatch h).baseSet false ∩ (twoPatch h).baseSet true := by
  constructor
  · show (1 / 2 : ℝ) < 1; norm_num
  · show (0 : ℝ) < 1 / 2; norm_num

theorem transition_twoPatch (h : G) (x : ℝ) :
    (twoPatch h).transition false true x = h⁻¹ := by
  show ((twoPatch h).triv true).coord (((twoPatch h).triv false).sect x) = h⁻¹
  show ((charts h true).toFun ((charts h false).invFun (x, 1))).2 = h⁻¹
  show (((x, (1 : G) * 1) : ℝ × G).2 * h⁻¹) = h⁻¹
  simp

abbrev Gc := Multiplicative ℝ

def hc : Gc := Multiplicative.ofAdd (1 : ℝ)

theorem hc_ne_one : hc ≠ 1 := by
  intro hcon
  have h1 : (1 : ℝ) = 0 := congrArg Multiplicative.toAdd hcon
  norm_num at h1

theorem transition_nontrivial :
    (twoPatch hc).transition false true (1 / 2 : ℝ) ≠ 1 := by
  rw [transition_twoPatch]
  intro hcon
  exact hc_ne_one (inv_eq_one.mp hcon)

theorem chartPoint_twoPatch_ne (c : Gc) :
    chartPoint ((twoPatch hc).triv false) c (1 / 2 : ℝ)
      ≠ chartPoint ((twoPatch hc).triv true) c (1 / 2 : ℝ) := by
  intro hcon
  have hEq := (chartPoint_eq_iff _ _ (half_mem_overlap hc).1 (half_mem_overlap hc).2 c c).mp hcon
  have h3 : c * (twoPatch hc).transition false true (1 / 2 : ℝ) = c * 1 := by
    rw [mul_one]; exact hEq.symm
  exact transition_nontrivial (mul_left_cancel h3)

theorem chartPoint_twoPatch_transport (c : Gc) :
    chartPoint ((twoPatch hc).triv false) c (1 / 2 : ℝ)
      = chartPoint ((twoPatch hc).triv true) (c * hc⁻¹) (1 / 2 : ℝ) := by
  refine (chartPoint_eq_iff _ _ (half_mem_overlap hc).1 (half_mem_overlap hc).2 c _).mpr ?_
  show c * hc⁻¹ = c * (twoPatch hc).transition false true (1 / 2 : ℝ)
  rw [transition_twoPatch]

theorem subdivision_crosses_seam :
    ∀ (t : ℕ → ℝ) (idx : ℕ → Bool) (N : ℕ), t 0 = 0 → (∀ m ≥ N, t m = 1) →
      Monotone t →
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), (id s : ℝ) ∈ (twoPatch hc).baseSet (idx n)) →
      idx 0 = false ∧ idx N = true := by
  intro t idx N ht0 htN htmono hwin
  constructor
  · have h0 : (0 : ℝ) ∈ (twoPatch hc).baseSet (idx 0) := by
      have hw := hwin 0 (t 0) ⟨le_rfl, htmono (Nat.zero_le 1)⟩
      rwa [ht0] at hw
    cases hb : idx 0 with
    | false => rfl
    | true =>
        rw [hb] at h0
        have hmem : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := h0
        simp at hmem
  · have h1 : (1 : ℝ) ∈ (twoPatch hc).baseSet (idx N) := by
      have hN1 : t N = 1 := htN N le_rfl
      have hw := hwin N (t N) ⟨le_rfl, htmono (Nat.le_succ N)⟩
      rwa [hN1] at hw
    cases hb : idx N with
    | true => rfl
    | false =>
        rw [hb] at h1
        have hmem : (1 : ℝ) ∈ Set.Iio (1 : ℝ) := h1
        simp at hmem

end CrossChartWitness

assert_no_sorry CrossChartWitness.patches_differ
assert_no_sorry CrossChartWitness.half_mem_overlap
assert_no_sorry CrossChartWitness.transition_twoPatch
assert_no_sorry CrossChartWitness.transition_nontrivial
assert_no_sorry CrossChartWitness.chartPoint_twoPatch_ne
assert_no_sorry CrossChartWitness.chartPoint_twoPatch_transport
assert_no_sorry CrossChartWitness.subdivision_crosses_seam

end PhysProof
