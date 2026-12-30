import PhysProof.Physics.Gravity.BoxEntropyGrid

/-! When the Surface Factor Is Above Zero — If the quantum rules hold, all places are alike and sharing fades, the entropy per wall area of large boxes tends to 0 only if no block has any entropy. One box with some lifts it above 0. -/

open Set Filter Function Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor
  PhysProof.Gravity.BoxEntropyGrid
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.PositiveSurfaceFactor

section

variable {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}

theorem box_mono (hs : IsBlockEntropy s) {L L' : Fin 3 → ℝ} (hL : ∀ j, 0 < L j)
    (h : ∀ j, L j ≤ L' j) : s (box L) ≤ s (box L') := by
  have h1 (M : Fin 3 → ℝ) (i : Fin 3) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      s (box (Function.update M i x)) ≤ s (box (Function.update M i y)) := by
    rw [← slab_eq_box, ← slab_eq_box]
    exact slab_mono hs M i hx hxy
  have h2 := h1 ![0, L 1, L 2] 0 (hL 0) (h 0)
  have h3 := h1 ![L' 0, 0, L 2] 1 (hL 1) (h 1)
  have h4 := h1 ![L' 0, L' 1, 0] 2 (hL 2) (h 2)
  have u0 : ∀ x y z : ℝ, Function.update ![0, y, z] 0 x = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u1 : ∀ x y z : ℝ, Function.update ![x, 0, z] 1 y = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u2 : ∀ x y z : ℝ, Function.update ![x, y, 0] 2 z = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have e (M : Fin 3 → ℝ) : M = ![M 0, M 1, M 2] := by ext j; fin_cases j <;> rfl
  rw [u0, u0] at h2
  rw [u1, u1] at h3
  rw [u2, u2] at h4
  rw [e L, e L']
  exact h2.trans (h3.trans h4)

theorem exists_rate (h : HasSurfaceFactor s σ) {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) :
    ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 (σ * wallArea L)) ∧
      ∀ t, 0 < t → s (box (t • L)) = f t * t ^ 2 := by
  refine ⟨fun t => s (box (t • L)) / t ^ 2, ?_, fun t ht => by field_simp⟩
  have h1 := (h L hL).tendsto_div_nhds_zero.add_const (σ * wallArea L)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [wallArea_smul]
  field_simp
  ring

theorem count_le {n : ℕ} {e k : ℝ} (hk : 0 ≤ k) : n * (e * k) ≤ (n + 1) * (|e| * k) := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self e) hk)
    (Nat.cast_nonneg (α := ℝ) n)
  have h2 : 0 ≤ |e| * k := by positivity
  linarith

theorem box_le_of_plates (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {a b c p q r δ : ℝ} (ha : ε ≤ a) (hb : ε ≤ b) (hc : ε ≤ c)
    (hp : ε ≤ p) (hq : ε ≤ q) (hr : ε ≤ r) (hδ : 0 < δ) : s (box ![a, b, c]) ≤
      |η r| * (a * b) + |η q| * (a * (c + r)) + |η p| * ((b + q) * (c + r)) +
        σ * (1 + 2 * δ) * wallArea ![a + p, b + q, c + r] := by
  have ha0 : 0 < a := hε.trans_le ha
  have hb0 : 0 < b := hε.trans_le hb
  have hc0 : 0 < c := hε.trans_le hc
  have hP : 0 < a + p := by linarith
  have hQ : 0 < b + q := by linarith
  have hR : 0 < c + r := by linarith
  have hfl (P : ℝ) (hP : 0 < P) : Tendsto (fun t : ℝ => (⌊P⁻¹ * t⌋₊ : ℝ) / t) atTop (𝓝 P⁻¹) :=
    tendsto_nat_floor_mul_div_atTop (by positivity)
  have t0 := hfl _ hP
  have t1 := hfl _ hQ
  have t2 := hfl _ hR
  obtain ⟨f0, b0, e0⟩ := exists_rate h (L := ![δ, 1, 1]) fun j => by fin_cases j <;> simp [hδ]
  obtain ⟨f1, b1, e1⟩ := exists_rate h (L := ![1, δ, 1]) fun j => by fin_cases j <;> simp [hδ]
  obtain ⟨f2, b2, e2⟩ := exists_rate h (L := ![1, 1, δ]) fun j => by fin_cases j <;> simp [hδ]
  have h1 := ((t0.mul t1).mul t2).mul_const (s (box ![a, b, c]))
  have h2 := (((((t0.mul t1).mul t2).mul_const (|η r| * (a * b))).add
    ((t0.mul t1).mul_const (|η q| * a))).add (t0.mul_const |η p|)).add
      (((t0.mul b0).add (t1.mul b1)).add (t2.mul b2))
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (a + p), eventually_ge_atTop (b + q),
      eventually_ge_atTop (c + r), eventually_ge_atTop (a / δ), eventually_ge_atTop (b / δ),
      eventually_ge_atTop (c / δ)] with t hp' hq' hr' ha' hb' hc'
    have ht0 : 0 < t := hP.trans_le hp'
    have hn (P : ℝ) (hP : 0 < P) (hPt : P ≤ t) :
        ∃ n : ℕ, (⌊P⁻¹ * t⌋₊ : ℝ) = n + 1 ∧ (n + 1) * P ≤ t := by
      have k1 : 1 ≤ P⁻¹ * t := by rwa [inv_mul_eq_div, one_le_div hP]
      have k2 : 0 < ⌊P⁻¹ * t⌋₊ := Nat.floor_pos.mpr k1
      have k3 : (⌊P⁻¹ * t⌋₊ : ℝ) ≤ P⁻¹ * t := Nat.floor_le (by positivity)
      obtain ⟨n, hn⟩ : ∃ n, ⌊P⁻¹ * t⌋₊ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos k2).symm⟩
      rw [hn] at k3 ⊢
      push_cast at k3 ⊢
      exact ⟨n, rfl, by rwa [inv_mul_eq_div, le_div_iff₀ hP] at k3⟩
    obtain ⟨l, el, hl⟩ := hn _ hP hp'
    obtain ⟨m, em, hm⟩ := hn _ hQ hq'
    obtain ⟨n, en, hn⟩ := hn _ hR hr'
    have k1 := lattice_le hs hε hf ha hb hc hp hq hr l m n (X := t) (Y := t) (Z := t)
      (by linarith) (by linarith) (by linarith)
    have ht1 : t ≤ t * 1 := (mul_one t).ge
    rw [div_le_iff₀ hδ] at ha' hb' hc'
    have p0 : s (box ![a, t, t]) ≤ s (box (t • ![δ, 1, 1])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [ha0, ht0, ht0, ha', ht1, ht1]
    have p1 : s (box ![t, b, t]) ≤ s (box (t • ![1, δ, 1])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [ht0, hb0, ht0, ht1, hb', ht1]
    have p2 : s (box ![t, t, c]) ≤ s (box (t • ![1, 1, δ])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [ht0, ht0, hc0, ht1, ht1, hc']
    have c2 := count_le (n := n) (e := η r) (k := a * b) (by positivity)
    have c1 := count_le (n := m) (e := η q) (k := a * t) (by positivity)
    have c0 := count_le (n := l) (e := η p) (k := t * t) (by positivity)
    rw [el, em, en]
    have hl0 : (0 : ℝ) ≤ l + 1 := by positivity
    have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
    have hn0 : (0 : ℝ) ≤ n + 1 := by positivity
    have k2 : (l + 1) * (m + 1) * (n + 1) * s (box ![a, b, c]) ≤
        (l + 1) * (m + 1) * (n + 1) * (|η r| * (a * b)) + (l + 1) * (m + 1) * (|η q| * (a * t)) +
          (l + 1) * (|η p| * (t * t)) + ((l + 1) * s (box (t • ![δ, 1, 1])) +
            (m + 1) * s (box (t • ![1, δ, 1])) + (n + 1) * s (box (t • ![1, 1, δ]))) := by
      have d2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hl0 hm0)
      have d1 := mul_le_mul_of_nonneg_left c1 hl0
      have q0 := mul_le_mul_of_nonneg_left p0 hl0
      have q1 := mul_le_mul_of_nonneg_left p1 hm0
      have q2 := mul_le_mul_of_nonneg_left p2 hn0
      linarith
    rw [e0 t ht0, e1 t ht0, e2 t ht0] at k2
    have k3 := div_le_div_of_nonneg_right k2 (pow_nonneg ht0.le 3)
    refine le_trans (le_of_eq ?_) (k3.trans (le_of_eq ?_))
    · field_simp
    · field_simp)
  simp only [wallArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3 ⊢
  have h4 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ (a + p) * (b + q) * (c + r) by positivity)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · field_simp
  · field_simp
    ring

theorem box_le (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {L g : Fin 3 → ℝ} (hL : ∀ j, ε ≤ L j) (hg : ∀ j, ε ≤ g j) :
    s (box L) ≤ |η (g 2)| * (L 0 * L 1) + |η (g 1)| * (L 0 * (L 2 + g 2)) +
      |η (g 0)| * ((L 1 + g 1) * (L 2 + g 2)) + σ * wallArea (L + g) := by
  have e (M : Fin 3 → ℝ) : M = ![M 0, M 1, M 2] := by ext j; fin_cases j <;> rfl
  have h1 : Tendsto (fun δ : ℝ => |η (g 2)| * (L 0 * L 1) + |η (g 1)| * (L 0 * (L 2 + g 2)) +
      |η (g 0)| * ((L 1 + g 1) * (L 2 + g 2)) + σ * (1 + 2 * δ) * wallArea (L + g))
      (𝓝[>] 0) (𝓝 (|η (g 2)| * (L 0 * L 1) + |η (g 1)| * (L 0 * (L 2 + g 2)) +
        |η (g 0)| * ((L 1 + g 1) * (L 2 + g 2)) + σ * (1 + 2 * 0) * wallArea (L + g))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero, mul_one] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have h2 := box_le_of_plates hs hε hf h (hL 0) (hL 1) (hL 2) (hg 0) (hg 1) (hg 2) hδ
  rw [← e L] at h2
  exact h2

theorem box_le_wallArea (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {L : Fin 3 → ℝ} {g : ℝ} (hL : ∀ j, ε ≤ L j) (hg : ε ≤ g) :
    s (box L) ≤ (σ + |η g| / 2) * wallArea fun j => L j + g := by
  have h1 := box_le hs hε hf h (g := fun _ => g) hL fun _ => hg
  have hg0 : 0 ≤ g := hε.le.trans hg
  have h0 (j : Fin 3) : 0 ≤ L j := hε.le.trans (hL j)
  have h2 : L 0 * L 1 ≤ (L 0 + g) * (L 1 + g) := by
    nlinarith [mul_nonneg (h0 0) hg0, mul_nonneg (h0 1) hg0, mul_nonneg hg0 hg0]
  have h3 : L 0 * (L 2 + g) ≤ (L 0 + g) * (L 2 + g) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [h0 2])
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (η g))
  have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (η g))
  simp only [wallArea, Pi.add_apply] at h1 ⊢
  linarith

theorem factor_isLeast (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) :
    IsLeast {k | ∀ (L : Fin 3 → ℝ) (g : ℝ), (∀ j, ε ≤ L j) → ε ≤ g →
      s (box L) ≤ (k + |η g| / 2) * wallArea fun j => L j + g} σ := by
  refine ⟨fun L g hL hg => box_le_wallArea hs hε hf h hL hg, fun k hk => ?_⟩
  obtain ⟨f, h1, e⟩ := exists_rate h (L := fun _ => 1) fun _ => one_pos
  have h2 : Tendsto (fun t : ℝ => √t / t) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_div_self']
    exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h3 := ((hη.comp Real.tendsto_sqrt_atTop).abs.div_const 2).const_add k
  have h4 := h3.mul (((h2.const_add 1).pow 2).const_mul 6)
  have h5 := le_of_tendsto_of_tendsto h1 h4 (by
    filter_upwards [eventually_ge_atTop ε, eventually_gt_atTop 0,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop ε] with t ht ht0 hg
    have h6 := hk (t • fun _ => 1) (√t) (fun j => by simpa using ht) hg
    rw [e t ht0] at h6
    simp only [wallArea, Pi.smul_apply, smul_eq_mul, mul_one] at h6
    refine le_of_mul_le_mul_right (h6.trans (le_of_eq ?_)) (pow_pos ht0 2)
    simp only [comp_apply]
    field_simp
    ring)
  simp only [wallArea, abs_zero, zero_div, add_zero] at h5
  linarith

theorem box_eq_zero (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s 0) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) : s (box L) = 0 := by
  refine le_antisymm ?_ (hs.nonneg _ (cuboid_mem_blocks 0 L))
  set M : Fin 3 → ℝ := fun j => max ε (L j) with hM
  have hη' : Tendsto (fun g => |η g|) atTop (𝓝 0) := by simpa using hη.abs
  have h1 (q r : ℝ) (hq : ε ≤ q) (hr : ε ≤ r) :
      s (box M) ≤ |η r| * (M 0 * M 1) + |η q| * (M 0 * (M 2 + r)) := by
    have h2 := (hη'.mul_const ((M 1 + q) * (M 2 + r))).const_add
      (|η r| * (M 0 * M 1) + |η q| * (M 0 * (M 2 + r)))
    rw [zero_mul, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop ε] with p hp
    have h3 := box_le hs hε hf h (L := M) (g := ![p, q, r]) (fun j => le_max_left _ _)
      fun j => by fin_cases j; exacts [hp, hq, hr]
    simpa using h3
  have h2 (r : ℝ) (hr : ε ≤ r) : s (box M) ≤ |η r| * (M 0 * M 1) := by
    have h3 := (hη'.mul_const (M 0 * (M 2 + r))).const_add (|η r| * (M 0 * M 1))
    rw [zero_mul, add_zero] at h3
    exact ge_of_tendsto h3 (by filter_upwards [eventually_ge_atTop ε] with q hq using h1 q r hq hr)
  have h3 := hη'.mul_const (M 0 * M 1)
  rw [zero_mul] at h3
  exact (box_mono hs hL fun j => le_max_right _ _).trans
    (ge_of_tendsto h3 (by filter_upwards [eventually_ge_atTop ε] with r hr using h2 r hr))

theorem entropy_empty (hs : IsBlockEntropy s)
    (h : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) = 0) : s ∅ = 0 := by
  have hb := slab_mem_blocks (fun _ => 1) 0
  have h1 := hs.strongSubadditive _ (hb 0 1) _ (hb 1 2)
  have h2 : s (slab (fun _ => 1) 0 (Ico 0 1)) = 0 := by
    rw [slab_eq_box]
    exact h _ fun j => by fin_cases j <;> simp
  have h3 : slab (fun _ => 1) 0 (Ico 0 1) ∩ slab (fun _ => 1) 0 (Ico 1 2) = (∅ : Set Space) := by
    rw [← slab_inter, Ico_inter_Ico]
    ext x
    simp [slab]
  rw [entropy_slab_eq hs _ 0 1 2, show (2 : ℝ) - 1 = 1 by norm_num, h2, h3] at h1
  linarith [hs.nonneg ∅ empty_mem_blocks, hs.nonneg _ (union_mem_blocks (hb 0 1) (hb 1 2))]

theorem factor_eq_zero_iff (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) :
    σ = 0 ↔ ∀ X ∈ blocks, s X = 0 := by
  classical
  constructor
  · rintro rfl
    have h1 := fun L hL => box_eq_zero hs hε hf hη h (L := L) hL
    have h2 := entropy_empty hs h1
    have h3 (a b : Fin 3 → ℝ) : s (cuboid a b) = 0 := by
      by_cases hab : ∀ j, a j < b j
      · rw [← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _)]
        exact h1 _ fun j => sub_pos.mpr (hab j)
      · obtain ⟨j, hj⟩ := not_forall.mp hab
        rw [show cuboid a b = ∅ from eq_empty_of_forall_notMem fun x hx =>
          hj ((hx j).1.trans_lt (hx j).2), h2]
    rintro _ ⟨F, rfl⟩
    induction F using Finset.induction_on with
    | empty => simpa using h2
    | insert p F hp ih =>
      rw [Finset.set_biUnion_insert]
      have h4 := union_le hs (cuboid_mem_blocks p.1 p.2) (Y := ⋃ q ∈ F, cuboid q.1 q.2) ⟨F, rfl⟩
      rw [h3, ih, add_zero] at h4
      exact le_antisymm h4 (hs.nonneg _ (union_mem_blocks (cuboid_mem_blocks _ _) ⟨F, rfl⟩))
  · intro h0
    obtain ⟨f, h1, e⟩ := exists_rate h (L := fun _ => 1) fun _ => one_pos
    have h2 : f =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have h3 := e t ht
      rw [box, h0 _ (cuboid_mem_blocks 0 _)] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_right (pow_pos ht 2).ne'
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) h1
    simp only [wallArea] at h3
    linarith

theorem factor_nonneg (hs : IsBlockEntropy s) (h : HasSurfaceFactor s σ) : 0 ≤ σ := by
  obtain ⟨f, h0, e⟩ := exists_rate h (L := fun _ => 1) fun _ => one_pos
  have h1 := ge_of_tendsto h0 (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h2 := hs.nonneg _ (cuboid_mem_blocks 0 (t • fun _ => 1))
    change 0 ≤ s (box _) at h2
    rw [e t ht] at h2
    exact nonneg_of_mul_nonneg_left h2 (pow_pos ht 2))
  simp only [wallArea] at h1
  linarith

theorem factor_pos_iff (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) :
    0 < σ ↔ ∃ X ∈ blocks, 0 < s X := by
  constructor
  · intro h0
    by_contra! h1
    exact h0.ne' ((factor_eq_zero_iff hs hε hf hη h).mpr fun X hX =>
      le_antisymm (h1 X hX) (hs.nonneg X hX))
  · rintro ⟨X, hX, h0⟩
    refine (factor_nonneg hs h).lt_of_ne fun h1 => h0.ne' ?_
    exact (factor_eq_zero_iff hs hε hf hη h).mp h1.symm X hX

theorem factor_pos_of_shared (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) {X Y : Set Space} (hX : X ∈ blocks)
    (hY : Y ∈ blocks) (h0 : 0 < s X + s Y - s (X ∪ Y)) : 0 < σ := by
  refine (factor_pos_iff hs hε hf hη h).mpr ?_
  by_contra! h1
  linarith [h1 X hX, h1 Y hY, hs.nonneg _ (union_mem_blocks hX hY)]

end

theorem factor_positive_iff_some_entropy {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞}
    {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hquantum : IsBlockEntropy (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hturn : SameInAllDirections (atRest S)) :
    ∃ σ ≤ 8 / ε ^ 2 * S₀.toReal, HasSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
        IsLeast {k | ∀ (L : Fin 3 → ℝ) (g : ℝ), (∀ j, ε ≤ L j) → ε ≤ g →
          atRest S (box L) ≤ (k + |η g| / 2) * wallArea fun j => L j + g} σ := by
  obtain ⟨σ, -, h1, h2⟩ := entropy_has_factor hε hS₀ hcell hquantum hshare hη hturn
  exact ⟨σ, h1, h2, factor_pos_iff hquantum hε hshare hη h2,
    factor_isLeast hquantum hε hshare hη h2⟩

assert_no_sorry factor_positive_iff_some_entropy
assert_pure_kernel box_le
assert_pure_kernel box_le_wallArea
assert_pure_kernel factor_isLeast
assert_pure_kernel factor_eq_zero_iff
assert_pure_kernel factor_pos_iff
assert_pure_kernel factor_pos_of_shared
assert_pure_kernel factor_positive_iff_some_entropy

end PhysProof.Gravity.PositiveSurfaceFactor
