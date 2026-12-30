import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Subadditive
import PhysProof.Physics.Gravity.ExactEntropyOneDimension

/-! Entropy of Wide Plates — If entropy is finite, non-negative, strongly subadditive, and equal for bent slices and frames moving across them, entropy per area can't depend on thickness, nor shared entropy on the gap. Casini (2004). -/

open Set Filter Topology PhysProof.Gravity.BentSlices PhysProof.Gravity.ExactEntropyOneDimension

noncomputable section

namespace PhysProof.Gravity.PlateEntropy

variable {E : Type*} [NormedAddCommGroup E]

def sliceIn (τ : E → ℝ) (X : Set E) : Set (ℝ × E) := (fun x => (τ x, x)) '' X

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsExactEntropyIn (P : Set (Set E)) (B : ℝ → ℝ × E → ℝ × E) (S : Set (ℝ × E) → ℝ) :
    Prop where
  nonneg : ∀ A, 0 ≤ S A
  strongSubadditive : ∀ (τ : E → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ →
    ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P → X ∩ Y ∈ P →
      S (sliceIn τ (X ∪ Y)) + S (sliceIn τ (X ∩ Y)) ≤ S (sliceIn τ X) + S (sliceIn τ Y)
  bending : ∀ (τ σ : E → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ → SlowerThanLight v σ →
    ∀ X ∈ P, EqOn τ σ (frontier X) → S (sliceIn τ X) = S (sliceIn σ X)
  shift : ∀ a A, S ((· + a) '' A) = S A
  boost : ∀ η A, S (B η '' A) = S A

abbrev Stack (E : Type*) := WithLp 2 (E × ℝ)

def base (p : Stack E) : E := p.fst

def height (p : Stack E) : ℝ := p.snd

def stack (x : E) (y : ℝ) : Stack E := WithLp.toLp 2 (x, y)

def thicken (A : Set (ℝ × E)) (I : Set ℝ) : Set (ℝ × Stack E) :=
  {q | (q.1, base q.2) ∈ A ∧ height q.2 ∈ I}

def raised (B : ℝ → ℝ × E → ℝ × E) (η : ℝ) (q : ℝ × Stack E) : ℝ × Stack E :=
  ((B η (q.1, base q.2)).1, stack (B η (q.1, base q.2)).2 (height q.2))

def average (S : Set (ℝ × Stack E) → ℝ) (A : Set (ℝ × E)) (n : ℕ) : ℝ :=
  S (thicken A (Ioo 0 n)) / n

def perLength (S : Set (ℝ × Stack E) → ℝ) (A : Set (ℝ × E)) : ℝ := |limUnder atTop (average S A)|

def block (X : Set E) (I : Set ℝ) : Set (Stack E) := {p | base p ∈ X ∧ height p ∈ I}

def stacked (P : Set (Set E)) : Set (Set (Stack E)) :=
  {Z | ∃ X ∈ P, ∃ a b : ℝ, Z = block X (Ioo a b)}

theorem norm_sq_stack (p : Stack E) : ‖p‖ ^ 2 = ‖base p‖ ^ 2 + height p ^ 2 := by
  have h : ‖p‖ ^ 2 = ‖base p‖ ^ 2 + ‖height p‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  rwa [Real.norm_eq_abs, sq_abs] at h

theorem norm_base_le (p : Stack E) : ‖base p‖ ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [norm_sq_stack]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg p)

theorem abs_height_le (p : Stack E) : |height p| ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [norm_sq_stack, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg p)

theorem continuous_base : Continuous (base : Stack E → E) := by
  unfold base; fun_prop

theorem continuous_height : Continuous (height : Stack E → ℝ) := by
  unfold height; fun_prop

omit [NormedAddCommGroup E] in
theorem thicken_sliceIn (τ : E → ℝ) (X : Set E) (I : Set ℝ) :
    thicken (sliceIn τ X) I = sliceIn (fun p => τ (base p)) (block X I) := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨⟨x, hx, h⟩, hI⟩
    have h1 : τ x = t := congrArg Prod.fst h
    have h2 : x = base p := congrArg Prod.snd h
    exact ⟨p, ⟨h2 ▸ hx, hI⟩, Prod.ext ((congrArg τ h2).symm.trans h1) rfl⟩
  · rintro ⟨q, ⟨hx, hI⟩, h⟩
    have h1 : τ (base q) = t := congrArg Prod.fst h
    have h2 : q = p := congrArg Prod.snd h
    exact ⟨⟨base q, hx, Prod.ext h1 (h2 ▸ rfl)⟩, h2 ▸ hI⟩

theorem isBounded_block {X : Set E} (hX : Bornology.IsBounded X) (a b : ℝ) :
    Bornology.IsBounded (block X (Ioo a b)) := by
  obtain ⟨R, hR⟩ := hX.exists_norm_le
  refine (isBounded_iff_forall_norm_le).mpr ⟨R + (|a| + |b|), fun p hp => ?_⟩
  have h1 := hR _ hp.1
  have h2 : |height p| ≤ |a| + |b| := by
    have := hp.2
    rw [abs_le]
    constructor <;> linarith [this.1, this.2, neg_abs_le a, le_abs_self b, abs_nonneg a,
      abs_nonneg b]
  have h3 := norm_sq_stack p
  rw [← sq_abs (height p)] at h3
  nlinarith [norm_nonneg (base p), abs_nonneg (height p), norm_nonneg p, abs_nonneg a, abs_nonneg b,
    mul_nonneg (norm_nonneg (base p)) (abs_nonneg (height p))]

theorem frontier_block_subset {X : Set E} {a b : ℝ} {p : Stack E}
    (hp : p ∈ frontier (block X (Ioo a b))) :
    base p ∈ closure X ∧ height p ∈ Icc a b ∧
      (base p ∈ frontier X ∨ height p = a ∨ height p = b) := by
  have h1 : base p ∈ closure X :=
    map_mem_closure continuous_base (frontier_subset_closure hp) fun q hq => hq.1
  have h2 : height p ∈ Icc a b := by
    have := map_mem_closure continuous_height (frontier_subset_closure hp)
      fun q (hq : q ∈ block X (Ioo a b)) => hq.2
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc this
  refine ⟨h1, h2, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨h3, h4, h5⟩ := hne
  have h6 : base p ∈ interior X := by
    by_contra h
    exact h3 ⟨h1, h⟩
  have h7 : IsOpen (block (interior X) (Ioo a b)) :=
    (isOpen_interior.preimage continuous_base).inter (isOpen_Ioo.preimage continuous_height)
  have h8 : block (interior X) (Ioo a b) ⊆ block X (Ioo a b) :=
    fun q hq => ⟨interior_subset hq.1, hq.2⟩
  exact hp.2 (interior_maximal h8 h7 ⟨h6, lt_of_le_of_ne h2.1 (Ne.symm h4), lt_of_le_of_ne h2.2 h5⟩)

theorem slowerThanLight_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set F}
    {τ σ : F → ℝ} {v : ℝ} (hτ : SlowerThanLight v τ) (hσ : SlowerThanLight v σ)
    (h : EqOn τ σ (frontier X)) [DecidablePred (· ∈ X)] :
    SlowerThanLight v fun x => if x ∈ X then σ x else τ x := by
  have key : ∀ x ∈ X, ∀ p ∉ X, |σ x - τ p| ≤ v * ‖x - p‖ := fun x hx p hp => by
    obtain ⟨z, hz, hsum⟩ := exists_edge_point hx hp
    have h1 := hσ x z
    have h2 := hτ z p
    rw [← h hz] at h1
    rw [norm_sub_rev x p, ← hsum, norm_sub_rev p z, norm_sub_rev z x]
    linarith [abs_sub_le (σ x) (τ z) (τ p)]
  intro x y
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · simpa [hx, hy] using hσ x y
  · simpa [hx, hy] using key x hx y hy
  · have := key y hy x hx
    rw [abs_sub_comm, norm_sub_rev] at this
    simpa [hx, hy] using this
  · simpa [hx, hy] using hτ x y

theorem slowerThanLight_base {v : ℝ} (hv : 0 ≤ v) {τ : E → ℝ} (hτ : SlowerThanLight v τ) :
    SlowerThanLight v fun p : Stack E => τ (base p) := fun p q =>
  (hτ _ _).trans (mul_le_mul_of_nonneg_left (norm_base_le (p - q)) hv)

theorem slowerThanLight_mono {v w : ℝ} (hvw : v ≤ w) {τ : E → ℝ} (hτ : SlowerThanLight v τ) :
    SlowerThanLight w τ := fun x y =>
  (hτ x y).trans (mul_le_mul_of_nonneg_right hvw (norm_nonneg _))

theorem slowerThanLight_blend {v δ K : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hK : 0 ≤ K) {τ σ : E → ℝ}
    (hτ : SlowerThanLight v τ) (hσ : SlowerThanLight v σ) (hb : ∀ x, |σ x - τ x| ≤ K) {χ : ℝ → ℝ}
    (hχ : ∀ s t, |χ s - χ t| ≤ δ * |s - t|) (h0 : ∀ s, 0 ≤ χ s) (h1 : ∀ s, χ s ≤ 1) :
    SlowerThanLight (v + δ * K)
      fun p : Stack E => τ (base p) + χ (height p) * (σ (base p) - τ (base p)) := by
  intro p q
  have hb1 : ‖base p - base q‖ ≤ ‖p - q‖ := norm_base_le (p - q)
  have hh1 : |height p - height q| ≤ ‖p - q‖ := abs_height_le (p - q)
  have e : τ (base p) + χ (height p) * (σ (base p) - τ (base p)) -
      (τ (base q) + χ (height q) * (σ (base q) - τ (base q))) =
      (1 - χ (height p)) * (τ (base p) - τ (base q)) + χ (height p) * (σ (base p) - σ (base q)) +
        (χ (height p) - χ (height q)) * (σ (base q) - τ (base q)) := by ring
  have h2 := mul_le_mul_of_nonneg_left (hτ (base p) (base q)) (sub_nonneg.mpr (h1 (height p)))
  have h3 := mul_le_mul_of_nonneg_left (hσ (base p) (base q)) (h0 (height p))
  have h4 := mul_le_mul (hχ (height p) (height q)) (hb (base q)) (abs_nonneg _)
    (mul_nonneg hδ (abs_nonneg _))
  have h5 := abs_add_le ((1 - χ (height p)) * (τ (base p) - τ (base q)) +
    χ (height p) * (σ (base p) - σ (base q)))
    ((χ (height p) - χ (height q)) * (σ (base q) - τ (base q)))
  have h6 := abs_add_le ((1 - χ (height p)) * (τ (base p) - τ (base q)))
    (χ (height p) * (σ (base p) - σ (base q)))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (h1 (height p))),
    abs_of_nonneg (h0 (height p))] at h6
  rw [abs_mul (χ (height p) - χ (height q))] at h5
  have h7 := mul_le_mul_of_nonneg_left hb1 hv
  have h8 := mul_le_mul_of_nonneg_left hh1 (mul_nonneg hδ hK)
  rw [e]
  calc _ ≤ v * ‖base p - base q‖ + δ * |height p - height q| * K := by linarith
    _ ≤ _ := by linarith

theorem image_shift_block (T : Stack E → ℝ) (X : Set E) (a b c : ℝ) :
    (· + ((0 : ℝ), stack (0 : E) c)) '' sliceIn (fun p => T (p + stack 0 c)) (block X (Ioo a b)) =
      sliceIn T (block X (Ioo (a + c) (b + c))) := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨_, ⟨q, ⟨hx, hI⟩, rfl⟩, h⟩
    have h1 : T (q + stack 0 c) + 0 = t := congrArg Prod.fst h
    have h2 : q + stack 0 c = p := congrArg Prod.snd h
    refine ⟨p, ⟨?_, ?_⟩, Prod.ext (by rw [← h1, add_zero, h2]) rfl⟩
    · have h3 : base p = base q := by
        rw [← h2]
        exact add_zero _
      rwa [h3]
    · have h3 : height p = height q + c := by
        rw [← h2]
        rfl
      rw [h3]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  · rintro ⟨q, ⟨hx, hI⟩, h⟩
    have h1 : T q = t := congrArg Prod.fst h
    have h2 : q = p := congrArg Prod.snd h
    subst h2
    have h3 : q - stack 0 c + stack 0 c = q := sub_add_cancel _ _
    have hb : base (q - stack 0 c) = base q := sub_zero _
    have hh : height (q - stack 0 c) = height q - c := rfl
    refine ⟨(t, q - stack 0 c), ⟨q - stack 0 c, ⟨?_, ?_⟩, Prod.ext ?_ rfl⟩, Prod.ext ?_ h3⟩
    · rwa [hb]
    · rw [hh]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    · change T (q - stack 0 c + stack 0 c) = t
      rw [h3, h1]
    · exact add_zero _

omit [NormedAddCommGroup E] in
theorem block_union (X : Set E) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    block X (Ioo a c) ∪ block X (Ioo b d) = block X (Ioo a d) := by
  ext p
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3.trans_le hcd⟩
    · exact ⟨h1, hab.trans_lt h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases lt_or_ge (height p) c with h | h
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, hbc.trans_le h, h3⟩

omit [NormedAddCommGroup E] in
theorem block_inter (X : Set E) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    block X (Ioo a c) ∩ block X (Ioo b d) = block X (Ioo b c) := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩
    exact ⟨h1, h2', h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, hab.trans_lt h2, h3⟩, h1, h2, h3.trans_le hcd⟩

section

variable {P : Set (Set E)} {B : ℝ → ℝ × Stack E → ℝ × Stack E} {S : Set (ℝ × Stack E) → ℝ}
  (hS : IsExactEntropyIn (stacked P) B S)

include hS

theorem entropy_shift_block (T : Stack E → ℝ) (X : Set E) (a b c : ℝ) :
    S (sliceIn T (block X (Ioo (a + c) (b + c)))) =
      S (sliceIn (fun p => T (p + stack 0 c)) (block X (Ioo a b))) := by
  rw [← image_shift_block, hS.shift]

theorem entropy_block_concave {T : Stack E → ℝ} {v : ℝ} (hv : v < 1) (hT : SlowerThanLight v T)
    {X : Set E} (hX : X ∈ P) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    S (sliceIn T (block X (Ioo a d))) + S (sliceIn T (block X (Ioo b c))) ≤
      S (sliceIn T (block X (Ioo a c))) + S (sliceIn T (block X (Ioo b d))) := by
  have h := hS.strongSubadditive T v hv hT (block X (Ioo a c)) ⟨X, hX, a, c, rfl⟩
    (block X (Ioo b d)) ⟨X, hX, b, d, rfl⟩ (by
      rw [block_union X hab hbc hcd]
      exact ⟨X, hX, a, d, rfl⟩) (by
      rw [block_inter X hab hcd]
      exact ⟨X, hX, b, c, rfl⟩)
  rwa [block_union X hab hbc hcd, block_inter X hab hcd] at h

theorem tendsto_perLength {τ : E → ℝ} {v : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ)
    {X : Set E} (hX : X ∈ P) :
    Tendsto (average S (sliceIn τ X)) atTop (𝓝 (perLength S (sliceIn τ X))) := by
  have hT := slowerThanLight_base (le_max_right v 0) (slowerThanLight_mono (le_max_left v 0) hτ)
  have hv' : max v 0 < 1 := max_lt hv zero_lt_one
  set T : Stack E → ℝ := fun p => τ (base p) with hTdef
  set w : ℝ → ℝ := fun l => S (sliceIn T (block X (Ioo 0 l))) with hw
  have hshift : ∀ a b, S (sliceIn T (block X (Ioo a b))) = w (b - a) := fun a b => by
    have h := entropy_shift_block hS T X 0 (b - a) a
    rw [zero_add, sub_add_cancel] at h
    rw [h]
    congr 2
    funext p
    exact congrArg τ (add_zero _)
  have hsub : Subadditive fun n : ℕ => w (n + 1) := fun m n => by
    have h := entropy_block_concave hS hv' hT hX (a := 0) (b := m) (c := m + 1) (d := m + n + 1)
      (Nat.cast_nonneg m) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [hshift m, hshift m] at h
    have h1 : (m : ℝ) + n + 1 - m = n + 1 := by ring
    rw [h1] at h
    have h2 := hS.nonneg (sliceIn T (block X (Ioo 0 (m + 1 - m))))
    push_cast
    change w (m + n + 1) + _ ≤ w (m + 1) + w (n + 1) at h
    linarith
  have hbdd : BddBelow (range fun n : ℕ => w (n + 1) / n) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (hS.nonneg _) (Nat.cast_nonneg n)⟩
  have hlim := hsub.tendsto_lim hbdd
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h1 : Tendsto (fun n : ℕ => w ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 hsub.lim) := by
    have h2 := hlim.mul hratio
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (n : ℝ) ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have h2 : Tendsto (fun n : ℕ => w n / n) atTop (𝓝 hsub.lim) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => w n / n) 1).mp h1
  have h3 : 0 ≤ hsub.lim :=
    ge_of_tendsto' h2 fun n => div_nonneg (hS.nonneg _) (Nat.cast_nonneg n)
  have h5 : average S (sliceIn τ X) = fun n : ℕ => w n / n := by
    funext n
    rw [average, thicken_sliceIn]
  rw [perLength, h5, h2.limUnder_eq, abs_of_nonneg h3]
  exact h2

end

def ramp (M : ℕ) (t : ℝ) : ℝ := min 1 (max 0 (t / M))

theorem ramp_nonneg (M : ℕ) (t : ℝ) : 0 ≤ ramp M t := le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (M : ℕ) (t : ℝ) : ramp M t ≤ 1 := min_le_left _ _

theorem ramp_of_nonpos (M : ℕ) {t : ℝ} (ht : t ≤ 0) : ramp M t = 0 := by
  have h : t / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg M)
  rw [ramp, max_eq_left h, min_eq_right zero_le_one]

theorem ramp_of_le {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : (M : ℝ) ≤ t) : ramp M t = 1 := by
  have h : 1 ≤ t / M := (one_le_div (by positivity)).mpr ht
  rw [ramp, min_eq_left (h.trans (le_max_right _ _))]

theorem abs_ramp_sub_le {M : ℕ} (hM : 0 < M) (s t : ℝ) : |ramp M s - ramp M t| ≤ (M : ℝ)⁻¹ * |s - t| := by
  have h1 := abs_min_sub_min_le_max 1 (max 0 (s / M)) 1 (max 0 (t / M))
  have h2 := abs_max_sub_max_le_max 0 (s / M) 0 (t / M)
  have h3 : ∀ x : ℝ, |x - x| ≤ |s / M - t / M| := fun x => by
    rw [sub_self, abs_zero]
    exact abs_nonneg _
  have h4 : |s / M - t / M| = (M : ℝ)⁻¹ * |s - t| := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [← sub_div, abs_div, abs_of_pos hM', div_eq_inv_mul]
  rw [← h4]
  exact h1.trans (max_le (h3 1) (h2.trans (max_le (h3 0) le_rfl)))

omit [NormedAddCommGroup E] in
theorem sliceIn_congr {τ σ : E → ℝ} {X : Set E} (h : EqOn τ σ X) : sliceIn τ X = sliceIn σ X :=
  image_congr fun x hx => by rw [h hx]

section

variable [NormedSpace ℝ E] {P : Set (Set E)} {B : ℝ → ℝ × Stack E → ℝ × Stack E}
  {S : Set (ℝ × Stack E) → ℝ}

theorem perLength_le_of_same_edge (hS : IsExactEntropyIn (stacked P) B S)
    (hP : ∀ X ∈ P, Bornology.IsBounded X) {τ σ : E → ℝ} {v : ℝ} (hv0 : 0 ≤ v) (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hσ : SlowerThanLight v σ) {X : Set E} (hX : X ∈ P)
    (hedge : EqOn τ σ (frontier X)) :
    perLength S (sliceIn τ X) ≤ perLength S (sliceIn σ X) := by
  classical
  obtain ⟨R, hR⟩ := (hP X hX).exists_norm_le
  set σ' : E → ℝ := fun x => if x ∈ X then σ x else τ x with hσ'
  have hσl : SlowerThanLight v σ' := slowerThanLight_glue hτ hσ hedge
  have hσX : EqOn σ' σ X := fun x hx => by simp [hσ', hx]
  have hσe : ∀ x ∈ frontier X, σ' x = τ x := fun x hx => by
    by_cases h : x ∈ X
    · simp [hσ', h, hedge hx]
    · simp [hσ', h]
  set K := |σ 0| + |τ 0| + 2 * (v * |R|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hb : ∀ x, |σ' x - τ x| ≤ K := fun x => by
    by_cases h : x ∈ X
    · have h1 := hσ x 0
      have h2 := hτ x 0
      rw [sub_zero] at h1 h2
      have h3 := mul_le_mul_of_nonneg_left ((hR x h).trans (le_abs_self R)) hv0
      have h4 : σ' x = σ x := hσX h
      rw [h4]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [neg_abs_le (σ 0), le_abs_self (σ 0), neg_abs_le (τ 0),
        le_abs_self (τ 0), h1.1, h1.2, h2.1, h2.2]
    · simp [hσ', h, hK0]
  obtain ⟨M, hM⟩ := exists_nat_gt (K / (1 - v))
  have hv1 : 0 < 1 - v := sub_pos.mpr hv
  have hM0 : (0 : ℝ) < M := (div_nonneg hK0 hv1.le).trans_lt hM
  have hM1 : 0 < M := by exact_mod_cast hM0
  have hw : v + (M : ℝ)⁻¹ * K < 1 := by
    rw [div_lt_iff₀ hv1] at hM
    have : (M : ℝ)⁻¹ * K < 1 - v := by
      rw [inv_mul_lt_iff₀ hM0]
      exact hM
    linarith
  set mix : (ℝ → ℝ) → Stack E → ℝ :=
    fun χ p => τ (base p) + χ (height p) * (σ' (base p) - τ (base p)) with hmix
  set C := S (sliceIn (mix (ramp M)) (block X (Ioo 0 (M + 1)))) +
    S (sliceIn (mix fun s => ramp M (-s)) (block X (Ioo (-(M : ℝ) - 1) 0))) with hC
  have hC0 : 0 ≤ C := add_nonneg (hS.nonneg _) (hS.nonneg _)
  have main : ∀ n : ℕ, 1 ≤ n →
      S (sliceIn (fun p => τ (base p)) (block X (Ioo 0 ((n + 2 * M : ℕ) : ℝ)))) ≤
        C + S (sliceIn (fun p => σ (base p)) (block X (Ioo 0 (n : ℝ)))) := fun n hn => by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set N : ℝ := ((n + 2 * M : ℕ) : ℝ) with hN
    have hN' : N = n + 2 * M := by
      rw [hN]
      push_cast
      ring
    set χ : ℝ → ℝ := fun s => min (ramp M s) (ramp M (N - s)) with hχ
    have hχl : ∀ s t, |χ s - χ t| ≤ (M : ℝ)⁻¹ * |s - t| := fun s t => by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_ramp_sub_le hM1 s t) ?_)
      refine (abs_ramp_sub_le hM1 _ _).trans (le_of_eq ?_)
      rw [show N - s - (N - t) = -(s - t) by ring, abs_neg]
    have hT : SlowerThanLight (v + (M : ℝ)⁻¹ * K) (mix χ) :=
      slowerThanLight_blend hv0 (by positivity) hK0 hτ hσl hb hχl
        (fun s => le_min (ramp_nonneg M _) (ramp_nonneg M _))
        (fun s => (min_le_left _ _).trans (ramp_le_one M _))
    have hτb : SlowerThanLight (v + (M : ℝ)⁻¹ * K) fun p : Stack E => τ (base p) :=
      slowerThanLight_mono (le_add_of_nonneg_right (by positivity)) (slowerThanLight_base hv0 hτ)
    have e1 : S (sliceIn (fun p => τ (base p)) (block X (Ioo 0 N))) =
        S (sliceIn (mix χ) (block X (Ioo 0 N))) := by
      refine hS.bending _ _ _ hw hτb hT _ ⟨X, hX, 0, N, rfl⟩ fun p hp => ?_
      obtain ⟨-, -, h | h | h⟩ := frontier_block_subset hp
      · simp [hmix, hσe _ h]
      · simp [hmix, hχ, h, ramp_of_nonpos, ramp_nonneg]
      · simp [hmix, hχ, h, ramp_of_nonpos, ramp_nonneg]
    have h1 := entropy_block_concave hS hw hT hX (a := 0) (b := M) (c := M + 1) (d := N - M)
      hM0.le (by linarith) (by linarith)
    have h2 := entropy_block_concave hS hw hT hX (a := 0) (b := N - M - 1) (c := N - M) (d := N)
      (by linarith) (by linarith) (by linarith)
    have e2 : sliceIn (mix χ) (block X (Ioo 0 (M + 1))) =
        sliceIn (mix (ramp M)) (block X (Ioo 0 (M + 1))) := sliceIn_congr fun p hp => by
      have h3 : ramp M (N - height p) = 1 := ramp_of_le hM1 (by linarith [hp.2.2])
      simp [hmix, hχ, h3, ramp_le_one]
    have e3 : S (sliceIn (mix χ) (block X (Ioo M (N - M)))) =
        S (sliceIn (fun p => σ (base p)) (block X (Ioo 0 (n : ℝ)))) := by
      have h4 : sliceIn (mix χ) (block X (Ioo M (N - M))) =
          sliceIn (fun p => σ (base p)) (block X (Ioo (0 + M) (n + M))) := by
        rw [zero_add, show (n : ℝ) + M = N - M by rw [hN']; ring]
        refine sliceIn_congr fun p hp => ?_
        have h3 : ramp M (N - height p) = 1 := ramp_of_le hM1 (by linarith [hp.2.2])
        have h5 : ramp M (height p) = 1 := ramp_of_le hM1 hp.2.1.le
        simp [hmix, hχ, h3, h5, hσX hp.1]
      rw [h4, entropy_shift_block hS]
      congr 2
      funext p
      exact congrArg σ (add_zero _)
    have e4 : S (sliceIn (mix χ) (block X (Ioo (N - M - 1) N))) =
        S (sliceIn (mix fun s => ramp M (-s)) (block X (Ioo (-(M : ℝ) - 1) 0))) := by
      have h4 := entropy_shift_block hS (mix χ) X (-(M : ℝ) - 1) 0 N
      rw [show -(M : ℝ) - 1 + N = N - M - 1 by ring, zero_add] at h4
      rw [h4]
      congr 1
      refine sliceIn_congr fun p hp => ?_
      have hh : height (p + stack 0 N) = height p + N := rfl
      have hbp : base (p + stack 0 N) = base p := add_zero _
      have h3 : ramp M (height p + N) = 1 := ramp_of_le hM1 (by linarith [hp.2.1])
      simp [hmix, hχ, hh, hbp, h3, ramp_le_one]
    rw [e1]
    rw [e2, e3] at h1
    rw [e4] at h2
    have p1 := hS.nonneg (sliceIn (mix χ) (block X (Ioo (M : ℝ) (M + 1))))
    have p2 := hS.nonneg (sliceIn (mix χ) (block X (Ioo (N - M - 1) (N - M))))
    linarith
  have l1 := (tendsto_perLength hS hv hτ hX).comp (tendsto_add_atTop_nat (2 * M))
  have l2 : Tendsto (fun n : ℕ => C / n + average S (sliceIn σ X) n) atTop
      (𝓝 (0 + perLength S (sliceIn σ X))) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).add (tendsto_perLength hS hv hσ hX)
  rw [zero_add] at l2
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, average, thicken_sliceIn]
  rw [← add_div]
  refine (div_le_div_of_nonneg_right (main n hn) (Nat.cast_nonneg _)).trans ?_
  refine div_le_div_of_nonneg_left (add_nonneg hC0 (hS.nonneg _)) hn' ?_
  push_cast
  linarith

omit [NormedSpace ℝ E] in
theorem thicken_shift (a : ℝ × E) (A : Set (ℝ × E)) (I : Set ℝ) :
    thicken ((· + a) '' A) I = (· + (a.1, stack a.2 0)) '' thicken A I := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨⟨q, hq, h⟩, hI⟩
    have h1 : q.1 + a.1 = t := congrArg Prod.fst h
    have h2 : q.2 + a.2 = base p := congrArg Prod.snd h
    refine ⟨(q.1, stack q.2 (height p)), ⟨hq, hI⟩, Prod.ext h1 ?_⟩
    exact WithLp.ofLp_injective 2 (Prod.ext h2 (add_zero _))
  · rintro ⟨q, ⟨hq, hI⟩, h⟩
    have h1 : q.1 + a.1 = t := congrArg Prod.fst h
    have h2 : q.2 + stack a.2 0 = p := congrArg Prod.snd h
    refine ⟨⟨(q.1, base q.2), hq, Prod.ext h1 (congrArg base h2)⟩, ?_⟩
    have h3 : height p = height q.2 := by
      rw [← h2]
      exact add_zero _
    rwa [h3]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem thicken_boost (B : ℝ → ℝ × E → ℝ × E) (η : ℝ) (A : Set (ℝ × E)) (I : Set ℝ) :
    thicken (B η '' A) I = raised B η '' thicken A I := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨⟨q, hq, h⟩, hI⟩
    have h1 : (B η q).1 = t := congrArg Prod.fst h
    have h2 : (B η q).2 = base p := congrArg Prod.snd h
    exact ⟨(q.1, stack q.2 (height p)), ⟨hq, hI⟩,
      Prod.ext h1 (WithLp.ofLp_injective 2 (Prod.ext h2 rfl))⟩
  · rintro ⟨q, ⟨hq, hI⟩, h⟩
    have h1 : (B η (q.1, base q.2)).1 = t := congrArg Prod.fst h
    have h2 : stack (B η (q.1, base q.2)).2 (height q.2) = p := congrArg Prod.snd h
    refine ⟨⟨(q.1, base q.2), hq, Prod.ext h1 (congrArg base h2)⟩, ?_⟩
    have h3 : height p = height q.2 := (congrArg height h2).symm
    change height p ∈ I
    rwa [h3]

theorem isExactEntropyIn_perLength {B : ℝ → ℝ × E → ℝ × E}
    (hS : IsExactEntropyIn (stacked P) (raised B) S) (hP : ∀ X ∈ P, Bornology.IsBounded X) :
    IsExactEntropyIn P B (perLength S) where
  nonneg A := abs_nonneg _
  strongSubadditive τ v hv hτ X hX Y hY hU hI := by
    refine le_of_tendsto_of_tendsto'
      ((tendsto_perLength hS hv hτ hU).add (tendsto_perLength hS hv hτ hI))
      ((tendsto_perLength hS hv hτ hX).add (tendsto_perLength hS hv hτ hY)) fun n => ?_
    simp only [average, thicken_sliceIn]
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have e1 : block X (Ioo 0 (n : ℝ)) ∪ block Y (Ioo 0 (n : ℝ)) =
        block (X ∪ Y) (Ioo 0 (n : ℝ)) := by
      ext p
      exact or_and_right.symm
    have e2 : block X (Ioo 0 (n : ℝ)) ∩ block Y (Ioo 0 (n : ℝ)) =
        block (X ∩ Y) (Ioo 0 (n : ℝ)) := by
      ext p
      exact (and_and_right).symm
    have h := hS.strongSubadditive _ _ (max_lt hv zero_lt_one)
      (slowerThanLight_base (le_max_right v 0) (slowerThanLight_mono (le_max_left v 0) hτ))
      _ ⟨X, hX, 0, n, rfl⟩ _ ⟨Y, hY, 0, n, rfl⟩ (e1 ▸ ⟨_, hU, 0, n, rfl⟩)
      (e2 ▸ ⟨_, hI, 0, n, rfl⟩)
    rwa [e1, e2] at h
  bending τ σ v hv hτ hσ X hX hedge := by
    have hτ' := slowerThanLight_mono (le_max_left v 0) hτ
    have hσ' := slowerThanLight_mono (le_max_left v 0) hσ
    have hv' : max v 0 < 1 := max_lt hv zero_lt_one
    exact le_antisymm
      (perLength_le_of_same_edge hS hP (le_max_right v 0) hv' hτ' hσ' hX hedge)
      (perLength_le_of_same_edge hS hP (le_max_right v 0) hv' hσ' hτ' hX hedge.symm)
  shift a A := by
    have h : average S ((· + a) '' A) = average S A := funext fun n => by
      rw [average, thicken_shift, hS.shift, average]
    rw [perLength, h, perLength]
  boost η A := by
    have h : average S (B η '' A) = average S A := funext fun n => by
      rw [average, thicken_boost, hS.boost, average]
    rw [perLength, h, perLength]

omit [NormedSpace ℝ E] in
theorem isBounded_of_mem_stacked (hP : ∀ X ∈ P, Bornology.IsBounded X) :
    ∀ Z ∈ stacked P, Bornology.IsBounded Z := by
  rintro _ ⟨X, hX, a, b, rfl⟩
  exact isBounded_block (hP X hX) a b

end

theorem isRegion_inter {X Y : Set ℝ} (hX : IsRegion X) (hY : IsRegion Y) : IsRegion (X ∩ Y) where
  isOpen := hX.isOpen.inter hY.isOpen
  isBounded := hX.isBounded.subset inter_subset_left
  finite_frontier := (hX.finite_frontier.union hY.finite_frontier).subset
    ((frontier_inter_subset X Y).trans (union_subset_union inter_subset_left inter_subset_right))

theorem isExactEntropy_of_in {S : Set (ℝ × ℝ) → ℝ}
    (hS : IsExactEntropyIn {X | IsRegion X} boosted S) : IsExactEntropy S where
  nonneg := hS.nonneg
  strongSubadditive τ v hv hτ X Y hX hY :=
    hS.strongSubadditive τ v hv hτ X hX Y hY (hX.union hY) (isRegion_inter hX hY)
  bending := hS.bending
  shift := hS.shift
  boost := hS.boost

abbrev Volume := Stack (Stack ℝ)

theorem norm_sq_volume (x y z : ℝ) :
    ‖(stack (stack x y) z : Volume)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_stack, show base (stack (stack x y) z) = stack x y from rfl, norm_sq_stack,
    show base (stack x y) = x from rfl, Real.norm_eq_abs, sq_abs]
  rfl

def plate (X : Set ℝ) (l m : ℝ) : Set Volume := block (block X (Ioo 0 l)) (Ioo 0 m)

def plates : Set (Set Volume) := stacked (stacked {X | IsRegion X})

def movingFrame : ℝ → ℝ × Volume → ℝ × Volume := raised (raised boosted)

def IsAreaDensity (S : Set (ℝ × Volume) → ℝ) (X : Set ℝ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℝ,
    (∀ l : ℕ, Tendsto (fun m : ℕ => S (sliceIn 0 (plate X (l + 1) (m + 1))) / (m + 1)) atTop
      (𝓝 (f l))) ∧ Tendsto (fun l : ℕ => f l / (l + 1)) atTop (𝓝 s)

theorem isExactEntropy_perArea {S : Set (ℝ × Volume) → ℝ}
    (hS : IsExactEntropyIn plates movingFrame S) :
    IsExactEntropyIn (stacked {X | IsRegion X}) (raised boosted) (perLength S) ∧
      IsExactEntropy (perLength (perLength S)) := by
  have h0 : ∀ X ∈ {X : Set ℝ | IsRegion X}, Bornology.IsBounded X := fun X hX => hX.isBounded
  have h1 := isExactEntropyIn_perLength hS (isBounded_of_mem_stacked h0)
  exact ⟨h1, isExactEntropy_of_in (isExactEntropyIn_perLength h1 h0)⟩

theorem isAreaDensity_perArea {S : Set (ℝ × Volume) → ℝ}
    (hS : IsExactEntropyIn plates movingFrame S) {X : Set ℝ} (hX : IsRegion X) :
    IsAreaDensity S X (perLength (perLength S) (slice 0 X)) := by
  have hflat : ∀ {F : Type} [NormedAddCommGroup F], SlowerThanLight 0 (0 : F → ℝ) :=
    fun x y => by simp
  refine ⟨fun l => perLength S (sliceIn 0 (block X (Ioo 0 (l + 1)))), fun l => ?_, ?_⟩
  · have h := (tendsto_perLength hS zero_lt_one hflat (X := block X (Ioo 0 ((l : ℝ) + 1)))
      ⟨X, hX, 0, l + 1, rfl⟩).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, average, thicken_sliceIn, plate]
    push_cast
    rfl
  · have h := (tendsto_perLength (isExactEntropy_perArea hS).1 zero_lt_one hflat hX).comp
      (tendsto_add_atTop_nat 1)
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, average, thicken_sliceIn]
    push_cast
    rfl

theorem plates_law {S : Set (ℝ × Volume) → ℝ} (hS : IsExactEntropyIn plates movingFrame S) :
    ∃ s i : ℝ, 0 ≤ i ∧ i ≤ s ∧ (∀ a b, a < b → IsAreaDensity S (Ioo a b) s) ∧
      ∀ a b c d, a < b → b < c → c < d →
        IsAreaDensity S (Ioo a b ∪ Ioo c d) (2 * s - i) := by
  have h := (isExactEntropy_perArea hS).2
  have hflat : SlowerThanLight 0 (0 : ℝ → ℝ) := fun x y => by simp
  refine ⟨oneInterval (perLength (perLength S)),
    oneInterval (perLength (perLength S)) - extraInterval (perLength (perLength S)),
    sub_nonneg.mpr h.extraInterval_le, sub_le_self _ h.extraInterval_nonneg, fun a b hab => ?_,
    fun a b c d hab hbc hcd => ?_⟩
  · rw [oneInterval, ← h.interval_const zero_lt_one hflat hab]
    exact isAreaDensity_perArea hS (isRegion_Ioo a b)
  · have h1 := h.pair_const zero_lt_one hflat hab hbc hcd
    have h2 : 2 * oneInterval (perLength (perLength S)) -
        (oneInterval (perLength (perLength S)) - extraInterval (perLength (perLength S))) =
        perLength (perLength S) (slice 0 (Ioo a b ∪ Ioo c d)) := by
      rw [h1, extraInterval, oneInterval]
      ring
    rw [h2]
    exact isAreaDensity_perArea hS ((isRegion_Ioo a b).union (isRegion_Ioo c d))

theorem IsAreaDensity.unique {S : Set (ℝ × Volume) → ℝ} {X : Set ℝ} {s t : ℝ}
    (hs : IsAreaDensity S X s) (ht : IsAreaDensity S X t) : s = t := by
  obtain ⟨f, hf, hs⟩ := hs
  obtain ⟨g, hg, ht⟩ := ht
  have h : f = g := funext fun l => tendsto_nhds_unique (hf l) (hg l)
  exact tendsto_nhds_unique hs (h ▸ ht)

theorem shared_between_plates {S : Set (ℝ × Volume) → ℝ}
    (hS : IsExactEntropyIn plates movingFrame S) :
    ∃ i : ℝ, 0 ≤ i ∧ ∀ a b c d, a < b → b < c → c < d → ∃ f : ℕ → ℝ,
      (∀ l : ℕ, Tendsto (fun m : ℕ => (S (sliceIn 0 (plate (Ioo a b) (l + 1) (m + 1))) +
        S (sliceIn 0 (plate (Ioo c d) (l + 1) (m + 1))) -
          S (sliceIn 0 (plate (Ioo a b ∪ Ioo c d) (l + 1) (m + 1)))) / (m + 1)) atTop
            (𝓝 (f l))) ∧ Tendsto (fun l : ℕ => f l / (l + 1)) atTop (𝓝 i) := by
  obtain ⟨s, i, h0, -, h1, h2⟩ := plates_law hS
  refine ⟨i, h0, fun a b c d hab hbc hcd => ?_⟩
  obtain ⟨f, hf, hf'⟩ := h1 a b hab
  obtain ⟨g, hg, hg'⟩ := h1 c d hcd
  obtain ⟨k, hk, hk'⟩ := h2 a b c d hab hbc hcd
  refine ⟨fun l => f l + g l - k l,
    fun l => (((hf l).add (hg l)).sub (hk l)).congr fun m => by ring, ?_⟩
  have h := (hf'.add hg').sub hk'
  rw [show s + s - (2 * s - i) = i by ring] at h
  exact h.congr fun l => by ring

theorem shared_between_plates_const {S : Set (ℝ × Volume) → ℝ}
    (hS : IsExactEntropyIn plates movingFrame S) {i : ℝ → ℝ} {s : ℝ}
    (hi : ∀ d, 0 < d → IsAreaDensity S (Ioo (-1) 0 ∪ Ioo d (d + 1)) (2 * s - i d))
    {d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') : i d = i d' := by
  obtain ⟨s', i', -, -, h1, h2⟩ := plates_law hS
  have key : ∀ d, 0 < d → 2 * s - i d = 2 * s' - i' := fun d hd =>
    (hi d hd).unique (h2 _ _ _ _ (by norm_num) hd (by linarith))
  linarith [key d hd, key d' hd']

theorem no_shared_between_plates_of_fade {S : Set (ℝ × Volume) → ℝ}
    (hS : IsExactEntropyIn plates movingFrame S) {i : ℝ → ℝ} {s : ℝ}
    (hs : IsAreaDensity S (Ioo 0 1) s)
    (hi : ∀ d, 0 < d → IsAreaDensity S (Ioo (-1) 0 ∪ Ioo d (d + 1)) (2 * s - i d))
    (hfade : ∀ ε > 0, ∃ d > 0, i d < ε) {d : ℝ} (hd : 0 < d) : i d = 0 := by
  obtain ⟨s', i', h0, -, h1, h2⟩ := plates_law hS
  have hs' : s = s' := hs.unique (h1 0 1 one_pos)
  have key : ∀ d, 0 < d → i d = i' := fun d hd => by
    have := (hi d hd).unique (h2 _ _ _ _ (by norm_num) hd (by linarith))
    rw [hs'] at this
    linarith
  rw [key d hd]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h0
  obtain ⟨d', hd', h3⟩ := hfade ε hε
  rw [key d' hd'] at h3
  linarith

assert_pure_kernel isExactEntropyIn_perLength
assert_pure_kernel isExactEntropy_perArea
assert_pure_kernel norm_sq_volume
assert_pure_kernel isAreaDensity_perArea
assert_pure_kernel IsAreaDensity.unique
assert_pure_kernel plates_law
assert_pure_kernel shared_between_plates
assert_pure_kernel shared_between_plates_const
assert_pure_kernel no_shared_between_plates_of_fade

end PhysProof.Gravity.PlateEntropy
