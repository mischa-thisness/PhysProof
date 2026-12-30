import PhysProof.Physics.Gravity.PlateEntropy

/-! Exact Rules Leave No Area Term — If entropy obeys Casini's rules exactly at every size, one bound on entropy per area holds for all parts of a layer, and what far plates share fades, all assumed, plates have no entropy per area. -/

open Set Filter Topology PhysProof.Gravity.BentSlices PhysProof.Gravity.ExactEntropyOneDimension
  PhysProof.Gravity.PlateEntropy

noncomputable section

namespace PhysProof.Gravity.ExactEntropyNoArea

theorem exists_intervals_in {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ X c, IsIntervals n X c ∧ X ⊆ Ioo 0 ε ∧ 0 < c ∧ c < ε := by
  induction n with
  | zero => exact ⟨∅, ε / 2, .nil _, empty_subset _, by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨X, c, h, hX, hc, hcε⟩ := ih
    refine ⟨_, _, h.cons (a := c + (ε - c) / 3) (b := c + (ε - c) / 2) (by linarith) (by linarith),
      union_subset hX fun x hx => ⟨?_, ?_⟩, by linarith, by linarith⟩
    · linarith [hx.1]
    · linarith [hx.2]

def FiniteInside (S : Set (ℝ × ℝ) → ℝ) (ε K : ℝ) : Prop :=
  ∀ X, IsRegion X → X ⊆ Ioo 0 ε → S (slice 0 X) ≤ K

section Line

variable {S : Set (ℝ × ℝ) → ℝ} {ε K : ℝ}

theorem extraInterval_eq_zero (hS : IsExactEntropy S) (hε : 0 < ε) (hK : FiniteInside S ε K) :
    extraInterval S = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) hS.extraInterval_nonneg
  obtain ⟨n, hn⟩ := exists_nat_gt (K / extraInterval S)
  obtain ⟨X, c, hX, hXε, -⟩ := exists_intervals_in hε (n + 1)
  have h1 := hK X hX.isRegion hXε
  rw [hS.entropy_intervals zero_lt_one (fun x y => by simp) hX] at h1
  have h2 := (div_lt_iff₀ h).mp hn
  have h3 := hS.nonneg (slice 0 (Ioo 0 1))
  change 0 ≤ oneInterval S at h3
  linarith

theorem all_intervals_hold_the_same (hS : IsExactEntropy S) (hε : 0 < ε)
    (hK : FiniteInside S ε K) {n : ℕ} {τ : ℝ → ℝ} {v : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ)
    {X : Set ℝ} {c : ℝ} (hX : IsIntervals (n + 1) X c) : S (slice τ X) = oneInterval S := by
  rw [hS.entropy_intervals hv hτ hX, extraInterval_eq_zero hS hε hK, mul_zero, add_zero]

theorem oneInterval_eq_zero (hS : IsExactEntropy S) (hε : 0 < ε) (hK : FiniteInside S ε K)
    (hfade : CorrelationsFade S) : oneInterval S = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (hS.nonneg _)
  obtain ⟨a, b, c, d, hab, hbc, hcd, h⟩ := hfade δ hδ
  rw [mutualInformation_const hS zero_lt_one (fun x y => by simp) hab hbc hcd,
    extraInterval_eq_zero hS hε hK] at h
  linarith

theorem no_entropy_in_intervals (hS : IsExactEntropy S) (hε : 0 < ε) (hK : FiniteInside S ε K)
    (hfade : CorrelationsFade S) {τ : ℝ → ℝ} {v a b : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ)
    (hab : a < b) : S (slice τ (Ioo a b)) = 0 := by
  rw [hS.interval_const hv hτ hab]
  exact oneInterval_eq_zero hS hε hK hfade

end Line

def FinitePerArea (S : Set (ℝ × Volume) → ℝ) (ε K : ℝ) : Prop :=
  ∀ X, IsRegion X → X ⊆ Ioo 0 ε → ∀ l m : ℕ,
    S (sliceIn 0 (plate X (l + 1) (m + 1))) ≤ K * (l + 1) * (m + 1)

def PlateSharingFades (S : Set (ℝ × Volume) → ℝ) : Prop :=
  ∀ δ > 0, ∃ a b c d p q r : ℝ, a < b ∧ b < c ∧ c < d ∧ IsAreaDensity S (Ioo a b) p ∧
    IsAreaDensity S (Ioo c d) q ∧ IsAreaDensity S (Ioo a b ∪ Ioo c d) r ∧ p + q - r < δ

section Plates

variable {S : Set (ℝ × Volume) → ℝ} {ε K : ℝ}

theorem IsAreaDensity.le (h : FinitePerArea S ε K) {X : Set ℝ} (hX : IsRegion X)
    (hXε : X ⊆ Ioo 0 ε) {s : ℝ} (hs : IsAreaDensity S X s) : s ≤ K := by
  obtain ⟨f, hf, hs⟩ := hs
  refine le_of_tendsto' hs fun l => ?_
  have hl : (0 : ℝ) < l + 1 := by positivity
  rw [div_le_iff₀ hl]
  refine le_of_tendsto' (hf l) fun m => ?_
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [div_le_iff₀ hm]
  exact h X hX hXε l m

theorem finiteInside_perArea (hS : IsExactEntropyIn plates movingFrame S)
    (h : FinitePerArea S ε K) : FiniteInside (perLength (perLength S)) ε K := fun _ hX hXε =>
  IsAreaDensity.le h hX hXε (isAreaDensity_perArea hS hX)

theorem all_stacks_hold_the_same (hS : IsExactEntropyIn plates movingFrame S) (hε : 0 < ε)
    (h : FinitePerArea S ε K) : ∃ s, 0 ≤ s ∧ ∀ (n : ℕ) (X : Set ℝ) (c : ℝ),
      IsIntervals (n + 1) X c → IsAreaDensity S X s := by
  have hA := (isExactEntropy_perArea hS).2
  refine ⟨oneInterval (perLength (perLength S)), hA.nonneg _, fun n X c hX => ?_⟩
  rw [← all_intervals_hold_the_same hA hε (finiteInside_perArea hS h) zero_lt_one
    (τ := 0) (fun x y => by simp) hX]
  exact isAreaDensity_perArea hS hX.isRegion

theorem no_area_term (hS : IsExactEntropyIn plates movingFrame S) (hε : 0 < ε)
    (h : FinitePerArea S ε K) (hfade : PlateSharingFades S) {a b : ℝ} (hab : a < b) :
    IsAreaDensity S (Ioo a b) 0 := by
  have hA := (isExactEntropy_perArea hS).2
  have h1 : CorrelationsFade (perLength (perLength S)) := fun δ hδ => by
    obtain ⟨a, b, c, d, p, q, r, hab, hbc, hcd, hp, hq, hr, hlt⟩ := hfade δ hδ
    refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
    rw [mutualInformation, ← hp.unique (isAreaDensity_perArea hS (isRegion_Ioo a b)),
      ← hq.unique (isAreaDensity_perArea hS (isRegion_Ioo c d)),
      ← hr.unique (isAreaDensity_perArea hS ((isRegion_Ioo a b).union (isRegion_Ioo c d)))]
    exact hlt
  rw [← no_entropy_in_intervals hA hε (finiteInside_perArea hS h) h1 zero_lt_one
    (τ := 0) (fun x y => by simp) hab]
  exact isAreaDensity_perArea hS (isRegion_Ioo a b)

theorem isIntervals_Ioo {a b : ℝ} (hab : a < b) : IsIntervals 1 (Ioo a b) b := by
  simpa using (IsIntervals.nil (a - 1)).cons (by linarith) hab

theorem plates_share_everything (hS : IsExactEntropyIn plates movingFrame S) (hε : 0 < ε)
    (h : FinitePerArea S ε K) : ∃ s, 0 ≤ s ∧ ∀ a b c d, a < b → b < c → c < d →
      IsAreaDensity S (Ioo a b) s ∧ IsAreaDensity S (Ioo c d) s ∧
        IsAreaDensity S (Ioo a b ∪ Ioo c d) s := by
  obtain ⟨s, h0, hs⟩ := all_stacks_hold_the_same hS hε h
  exact ⟨s, h0, fun a b c d hab hbc hcd => ⟨hs 0 _ _ (isIntervals_Ioo hab),
    hs 0 _ _ (isIntervals_Ioo hcd), hs 1 _ _ ((isIntervals_Ioo hab).cons hbc hcd)⟩⟩

theorem sharing_fades_iff (hS : IsExactEntropyIn plates movingFrame S) (hε : 0 < ε)
    (h : FinitePerArea S ε K) :
    PlateSharingFades S ↔ ∀ a b, a < b → IsAreaDensity S (Ioo a b) 0 := by
  refine ⟨fun hf a b hab => no_area_term hS hε h hf hab, fun h0 δ hδ => ?_⟩
  obtain ⟨s, -, hs⟩ := plates_share_everything hS hε h
  obtain ⟨h1, h2, h3⟩ := hs 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h4 : s = 0 := h1.unique (h0 0 1 (by norm_num))
  exact ⟨0, 1, 2, 3, s, s, s, by norm_num, by norm_num, by norm_num, h1, h2, h3, by linarith⟩

end Plates

assert_no_sorry no_area_term
assert_pure_kernel no_entropy_in_intervals
assert_pure_kernel all_stacks_hold_the_same
assert_pure_kernel no_area_term
assert_pure_kernel plates_share_everything
assert_pure_kernel sharing_fades_iff

end PhysProof.Gravity.ExactEntropyNoArea
