import PhysProof.Targets.GridIsoperimetry.Core
import PhysProof.Physics.Quantum.GridEdgeBell

/-! Grid AGSP — This module develops pure-kernel polynomial spectral filters, bipartite operator/state Schmidt rank predicates across `(A, Aᶜ)`. -/

set_option linter.style.longLine false

noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator symmDiff
open Kronecker

namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem card_vertex (L : ℕ) : Fintype.card (Vertex L) = L ^ 2 := by
  simp [Vertex, sq]

def edgeDirSource {L : ℕ} (e : Edge L) : Bool × Vertex L :=
  (decide (e.val.1.1 = e.val.2.1), e.val.1)

theorem edgeDirSource_injective (L : ℕ) :
    Function.Injective (edgeDirSource (L := L)) := by
  intro e f hef
  have hb : decide (e.val.1.1 = e.val.2.1) = decide (f.val.1.1 = f.val.2.1) :=
    congrArg Prod.fst hef
  have hv : e.val.1 = f.val.1 := congrArg Prod.snd hef
  apply Subtype.ext
  apply Prod.ext hv
  rcases e.property with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
  · have hne_e : e.val.1.1 ≠ e.val.2.1 := by
      intro h
      have := congrArg Fin.val h
      omega
    have hne_f : f.val.1.1 ≠ f.val.2.1 := by
      simpa [hne_e] using hb.symm
    rcases f.property with ⟨hf₁, hf₂⟩ | ⟨hf₁, _⟩
    · apply Prod.ext
      · apply Fin.ext
        have hv1 := congrArg (fun u : Vertex L => u.1.val) hv
        omega
      · exact he₂.symm.trans ((congrArg Prod.snd hv).trans hf₂)
    · exact (hne_f hf₁).elim
  · have h_f : f.val.1.1 = f.val.2.1 := by
      simpa [he₁] using hb.symm
    rcases f.property with ⟨hf₁, _⟩ | ⟨_, hf₂⟩
    · have := congrArg Fin.val h_f
      omega
    · apply Prod.ext
      · exact he₁.symm.trans ((congrArg Prod.fst hv).trans h_f)
      · apply Fin.ext
        have hv2 := congrArg (fun u : Vertex L => u.2.val) hv
        omega

theorem card_edge_le (L : ℕ) : Fintype.card (Edge L) ≤ 2 * L ^ 2 := by
  calc
    Fintype.card (Edge L) ≤ Fintype.card (Bool × Vertex L) :=
      Fintype.card_le_of_injective edgeDirSource (edgeDirSource_injective L)
    _ = 2 * L ^ 2 := by simp [Vertex, sq]

theorem opNorm_hamiltonian_le_card {L q : ℕ} {J : ℝ}
    {hv : Vertex L → Operator L q} {he : Edge L → Operator L q}
    (hH : IsGridHamiltonian J hv he) :
    opNorm (Hamiltonian hv he) ≤
      ((Fintype.card (Vertex L) : ℝ) + Fintype.card (Edge L)) * J := by
  classical
  unfold opNorm Hamiltonian asMap
  rw [map_add, map_sum, map_sum]
  calc
    ‖(∑ x : Vertex L, Matrix.toEuclideanCLM (n := Configuration L q) (𝕜 := ℂ) (hv x)) +
        ∑ x : Edge L, Matrix.toEuclideanCLM (n := Configuration L q) (𝕜 := ℂ) (he x)‖
      ≤ ‖∑ x : Vertex L, Matrix.toEuclideanCLM (n := Configuration L q) (𝕜 := ℂ) (hv x)‖ +
          ‖∑ x : Edge L, Matrix.toEuclideanCLM (n := Configuration L q) (𝕜 := ℂ) (he x)‖ :=
        norm_add_le _ _
    _ ≤ (∑ x : Vertex L, opNorm (hv x)) + ∑ x : Edge L, opNorm (he x) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _x : Vertex L, J) + ∑ _x : Edge L, J :=
        add_le_add (Finset.sum_le_sum fun v _ => (hH.1 v).2)
          (Finset.sum_le_sum fun e _ => (hH.2.1 e).2)
    _ = ((Fintype.card (Vertex L) : ℝ) + Fintype.card (Edge L)) * J := by
        simp [add_mul]

theorem opNorm_hamiltonian_le {L q : ℕ} {J : ℝ}
    {hv : Vertex L → Operator L q} {he : Edge L → Operator L q}
    (hH : IsGridHamiltonian J hv he) :
    opNorm (Hamiltonian hv he) ≤ (3 * (L : ℝ) ^ 2) * J := by
  classical
  by_cases hL : L = 0
  · subst hL
    simp [Hamiltonian, opNorm, asMap]
  · have hpos : 0 < L := Nat.pos_of_ne_zero hL
    let v₀ : Vertex L := (⟨0, hpos⟩, ⟨0, hpos⟩)
    have hJ : 0 ≤ J := (norm_nonneg (asMap (hv v₀))).trans (hH.1 v₀).2
    have hcard : (Fintype.card (Vertex L) : ℝ) + Fintype.card (Edge L) ≤ 3 * (L : ℝ) ^ 2 := by
      have he_le : (Fintype.card (Edge L) : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
        exact_mod_cast card_edge_le L
      have hv_eq : (Fintype.card (Vertex L) : ℝ) = (L : ℝ) ^ 2 := by
        exact_mod_cast card_vertex L
      linarith
    exact (opNorm_hamiltonian_le_card hH).trans (mul_le_mul_of_nonneg_right hcard hJ)

theorem abs_expectation_le_opNorm_mul_sq {L q : ℕ} (H : Operator L q) (ψ : State L q) :
    |(inner ℂ ψ (asMap H ψ)).re| ≤ opNorm H * ‖ψ‖ ^ 2 := by
  calc
    |(inner ℂ ψ (asMap H ψ)).re| ≤ ‖inner ℂ ψ (asMap H ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖asMap H ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (opNorm H * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left ((asMap H).le_opNorm ψ) (norm_nonneg _)
    _ = opNorm H * ‖ψ‖ ^ 2 := by ring

theorem abs_expectation_hamiltonian_le {L q : ℕ} {J : ℝ}
    {hv : Vertex L → Operator L q} {he : Edge L → Operator L q}
    (hH : IsGridHamiltonian J hv he) (ψ : State L q) :
    |(inner ℂ ψ (asMap (Hamiltonian hv he) ψ)).re| ≤
      opNorm (Hamiltonian hv he) * ‖ψ‖ ^ 2 ∧
    |(inner ℂ ψ (asMap (Hamiltonian hv he) ψ)).re| ≤
      (3 * (L : ℝ) ^ 2) * J * ‖ψ‖ ^ 2 := by
  have h1 := abs_expectation_le_opNorm_mul_sq (Hamiltonian hv he) ψ
  refine ⟨h1, h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (opNorm_hamiltonian_le hH) (sq_nonneg ‖ψ‖)

theorem groundEnergy_le_opNorm {L q : ℕ} {H : Operator L q} {Ω : State L q} {E₀ : ℝ}
    (hground : UniqueGround H Ω E₀) :
    |E₀| ≤ opNorm H ∧ E₀ ≤ opNorm H := by
  have hexp : (inner ℂ Ω (asMap H Ω)).re = E₀ := by
    rw [hground.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, hground.1]
    simp
  have habs : |E₀| ≤ opNorm H := by
    have h := abs_expectation_le_opNorm_mul_sq H Ω
    simpa [hexp, hground.1] using h
  exact ⟨habs, (le_abs_self E₀).trans habs⟩

theorem ground_add_gap_le_of_exists_orthogonal {L q : ℕ}
    {H : Operator L q} {Ω : State L q} {E₀ Δ E_max : ℝ}
    (hgap : FullSystemGap H Ω E₀ Δ)
    (hmax : ∀ ψ : State L q, (inner ℂ ψ (asMap H ψ)).re ≤ E_max * ‖ψ‖ ^ 2)
    (horth : ∃ ψ : State L q, ψ ≠ 0 ∧ inner ℂ Ω ψ = 0) :
    E₀ + Δ ≤ E_max := by
  obtain ⟨ψ, hne, hψ₀⟩ := horth
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hz : ‖inner ℂ Ω ψ‖ ^ 2 = 0 := by simp [hψ₀]
  have hlow := hgap ψ
  rw [hz] at hlow
  have hhigh := hmax ψ
  nlinarith

theorem exists_nonzero_orthogonal_grid {L q : ℕ} (hL : 1 ≤ L) (hq : 2 ≤ q)
    (Ω : State L q) :
    ∃ ψ : State L q, ψ ≠ 0 ∧ inner ℂ Ω ψ = 0 := by
  classical
  have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hq0 : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_two hq
  let c₀ : Configuration L q := fun _ => ⟨0, hq0⟩
  let c₁ : Configuration L q := fun _ => ⟨1, hq⟩
  have hc : c₀ ≠ c₁ := by
    intro h
    have hv := congrFun h (⟨0, hL0⟩, ⟨0, hL0⟩)
    simp [c₀, c₁] at hv
  let e₀ : State L q := PiLp.single 2 c₀ 1
  let e₁ : State L q := PiLp.single 2 c₁ 1
  by_cases h0 : inner ℂ Ω e₀ = 0
  · refine ⟨e₀, ?_, h0⟩
    intro he0
    have hn : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    simp [he0] at hn
  · let ψ : State L q := (inner ℂ Ω e₀) • e₁ - (inner ℂ Ω e₁) • e₀
    refine ⟨ψ, ?_, ?_⟩
    · intro hψ
      have hval := congrArg (fun f : State L q => f c₁) hψ
      change (inner ℂ Ω e₀) * e₁ c₁ - (inner ℂ Ω e₁) * e₀ c₁ = 0 at hval
      exact h0 (by simpa [e₀, e₁, hc] using hval)
    · rw [inner_sub_right, inner_smul_right, inner_smul_right]
      ring

def affineFilterStepCLM {L q : ℕ} (H : Operator L q) (c E₀ : ℝ) :
    State L q →L[ℂ] State L q :=
  (((c - E₀)⁻¹ : ℝ) : ℂ) • (((c : ℂ) • ContinuousLinearMap.id ℂ (State L q)) - asMap H)

def spectralStepCLM {L q : ℕ} (H : Operator L q) (E₀ E_max : ℝ) :
    State L q →L[ℂ] State L q :=
  affineFilterStepCLM H E_max E₀

def richardsonCenter (E₀ Δ E_max : ℝ) : ℝ :=
  (E_max + E₀ + Δ) / 2

def richardsonFilterCLM {L q : ℕ} (H : Operator L q) (E₀ Δ E_max : ℝ) :
    State L q →L[ℂ] State L q :=
  affineFilterStepCLM H (richardsonCenter E₀ Δ E_max) E₀

def richardsonRatio (E₀ Δ E_max : ℝ) : ℝ :=
  (E_max - E₀ - Δ) / (E_max - E₀ + Δ)

theorem richardsonRatio_bounds {E₀ Δ E_max : ℝ} (hΔ : 0 < Δ) (hceil : E₀ + Δ ≤ E_max) :
    0 ≤ richardsonRatio E₀ Δ E_max ∧ richardsonRatio E₀ Δ E_max < 1 := by
  unfold richardsonRatio
  have hden : 0 < E_max - E₀ + Δ := by linarith [hΔ, hceil]
  refine ⟨div_nonneg (by linarith [hceil]) hden.le, ?_⟩
  rw [div_lt_one hden]
  linarith [hΔ]

private theorem asMap_isSymmetric {L q : ℕ} {H : Operator L q} (hH : H.IsHermitian) :
    ∀ x y : State L q, inner ℂ (asMap H x) y = inner ℂ x (asMap H y) := by
  have hsym : (asMap H).toLinearMap.IsSymmetric := by
    simpa only [asMap, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH)
  exact fun x y => hsym x y

private theorem affineFilterStepCLM_isSymmetric {L q : ℕ} {H : Operator L q}
    (hH : H.IsHermitian) (c E₀ : ℝ) :
    ∀ x y : State L q,
      inner ℂ (affineFilterStepCLM H c E₀ x) y =
        inner ℂ x (affineFilterStepCLM H c E₀ y) := by
  intro x y
  simp only [affineFilterStepCLM, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, Complex.conj_ofReal]
  rw [asMap_isSymmetric hH x y]

theorem affineFilterStepCLM_fixed_point {L q : ℕ} {H : Operator L q} {Ω : State L q}
    {c E₀ : ℝ} (heigen : asMap H Ω = (E₀ : ℂ) • Ω) (hc : c ≠ E₀) :
    affineFilterStepCLM H c E₀ Ω = Ω := by
  have hne : c - E₀ ≠ 0 := sub_ne_zero.mpr hc
  simp only [affineFilterStepCLM, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, heigen]
  rw [← sub_smul, smul_smul]
  have hscalar : (((c - E₀)⁻¹ : ℝ) : ℂ) * ((c : ℂ) - (E₀ : ℂ)) = 1 := by
    norm_cast
    exact inv_mul_cancel₀ hne
  rw [hscalar, one_smul]

theorem spectralStepCLM_pow_ground {L q : ℕ} {H : Operator L q} {Ω : State L q}
    {E₀ E_max : ℝ} (heigen : asMap H Ω = (E₀ : ℂ) • Ω) (hE : E₀ < E_max) (m : ℕ) :
    (spectralStepCLM H E₀ E_max ^ m) Ω = Ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change spectralStepCLM H E₀ E_max ((spectralStepCLM H E₀ E_max ^ m) Ω) = Ω
    rw [ih]
    exact affineFilterStepCLM_fixed_point heigen (ne_of_gt hE)

theorem richardsonFilterCLM_pow_ground {L q : ℕ} {H : Operator L q} {Ω : State L q}
    {E₀ Δ E_max : ℝ} (heigen : asMap H Ω = (E₀ : ℂ) • Ω)
    (hΔ : 0 < Δ) (hceil : E₀ + Δ ≤ E_max) (m : ℕ) :
    (richardsonFilterCLM H E₀ Δ E_max ^ m) Ω = Ω ∧
    (richardsonFilterCLM H E₀ Δ E_max)^[m] Ω = Ω := by
  have hc : richardsonCenter E₀ Δ E_max ≠ E₀ := by
    unfold richardsonCenter
    linarith [hΔ, hceil]
  have hstep : richardsonFilterCLM H E₀ Δ E_max Ω = Ω :=
    affineFilterStepCLM_fixed_point heigen hc
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      change richardsonFilterCLM H E₀ Δ E_max ((richardsonFilterCLM H E₀ Δ E_max ^ m) Ω) = Ω
      rw [ih.1, hstep]
    · rw [Function.iterate_succ_apply, hstep, ih.2]

theorem affineFilterStepCLM_orthogonal_invariant {L q : ℕ} {H : Operator L q}
    {Ω ψ : State L q} {E₀ : ℝ} (c : ℝ) (hH : H.IsHermitian)
    (heigen : asMap H Ω = (E₀ : ℂ) • Ω) (horth : inner ℂ Ω ψ = 0) :
    inner ℂ Ω (affineFilterStepCLM H c E₀ ψ) = 0 := by
  have hHψ : inner ℂ Ω (asMap H ψ) = 0 := by
    rw [← asMap_isSymmetric hH Ω ψ, heigen, inner_smul_left, horth, mul_zero]
  simp only [affineFilterStepCLM, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    inner_smul_right, inner_sub_right, horth, hHψ, mul_zero, sub_zero]

theorem spectralStepCLM_orthogonal_invariant {L q : ℕ} {H : Operator L q}
    {Ω ψ : State L q} {E₀ E_max : ℝ} (hH : H.IsHermitian)
    (heigen : asMap H Ω = (E₀ : ℂ) • Ω) (horth : inner ℂ Ω ψ = 0) :
    inner ℂ Ω (spectralStepCLM H E₀ E_max ψ) = 0 :=
  affineFilterStepCLM_orthogonal_invariant E_max hH heigen horth

theorem richardsonFilterCLM_pow_orthogonal_invariant {L q : ℕ} {H : Operator L q}
    {Ω ψ : State L q} {E₀ Δ E_max : ℝ} (hH : H.IsHermitian)
    (heigen : asMap H Ω = (E₀ : ℂ) • Ω) (horth : inner ℂ Ω ψ = 0) (m : ℕ) :
    inner ℂ Ω ((richardsonFilterCLM H E₀ Δ E_max ^ m) ψ) = 0 := by
  induction m with
  | zero => simpa using horth
  | succ m ih =>
    rw [pow_succ']
    change inner ℂ Ω (richardsonFilterCLM H E₀ Δ E_max
      ((richardsonFilterCLM H E₀ Δ E_max ^ m) ψ)) = 0
    exact affineFilterStepCLM_orthogonal_invariant _ hH heigen ih

theorem orthogonal_rayleigh_interval {L q : ℕ} {H : Operator L q} {Ω ψ : State L q}
    {E₀ Δ E_max : ℝ} (hgap : FullSystemGap H Ω E₀ Δ)
    (hmax : ∀ φ : State L q, (inner ℂ φ (asMap H φ)).re ≤ E_max * ‖φ‖ ^ 2)
    (horth : inner ℂ Ω ψ = 0) :
    (E₀ + Δ) * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (asMap H ψ)).re ∧
    (inner ℂ ψ (asMap H ψ)).re ≤ E_max * ‖ψ‖ ^ 2 := by
  have hz : ‖inner ℂ Ω ψ‖ ^ 2 = 0 := by simp [horth]
  have hg := hgap ψ
  rw [hz] at hg
  exact ⟨by linarith, hmax ψ⟩

private theorem symmetric_norm_le_of_quad_on_orthogonal {L q : ℕ}
    (B : State L q →L[ℂ] State L q) (Ω : State L q) (R : ℝ) (hR : 0 ≤ R)
    (hsym : ∀ x y : State L q, inner ℂ (B x) y = inner ℂ x (B y))
    (hinv : ∀ x : State L q, inner ℂ Ω x = 0 → inner ℂ Ω (B x) = 0)
    (hquad : ∀ x : State L q, inner ℂ Ω x = 0 → |(inner ℂ x (B x)).re| ≤ R * ‖x‖ ^ 2)
    (ψ : State L q) (hψ : inner ℂ Ω ψ = 0) :
    ‖B ψ‖ ≤ R * ‖ψ‖ := by
  by_cases hBψ : B ψ = 0
  · rw [hBψ, norm_zero]
    exact mul_nonneg hR (norm_nonneg ψ)
  · have hBpos : 0 < ‖B ψ‖ := norm_pos_iff.mpr hBψ
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      apply hBψ
      simp [h0]
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let s : ℝ := ‖ψ‖ / ‖B ψ‖
    have hs_nonneg : 0 ≤ s := div_nonneg hψpos.le hBpos.le
    let u : State L q := (s : ℂ) • B ψ
    have hu_orth : inner ℂ Ω u = 0 := by
      simp only [u, inner_smul_right, hinv ψ hψ, mul_zero]
    have hadd_orth : inner ℂ Ω (u + ψ) = 0 := by
      rw [inner_add_right, hu_orth, hψ, add_zero]
    have hsub_orth : inner ℂ Ω (u - ψ) = 0 := by
      rw [inner_sub_right, hu_orth, hψ, sub_zero]
    have hvu : (inner ℂ ψ (B u)).re = (inner ℂ u (B ψ)).re := by
      have hc : inner ℂ ψ (B u) = starRingEnd ℂ (inner ℂ u (B ψ)) := by
        rw [← hsym ψ u, inner_conj_symm]
      rw [hc, Complex.conj_re]
    have hpol : 4 * (inner ℂ u (B ψ)).re =
        (inner ℂ (u + ψ) (B (u + ψ))).re - (inner ℂ (u - ψ) (B (u - ψ))).re := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, Complex.add_re, Complex.sub_re, hvu]
      ring
    have hq_add : (inner ℂ (u + ψ) (B (u + ψ))).re ≤ R * ‖u + ψ‖ ^ 2 :=
      (le_abs_self _).trans (hquad (u + ψ) hadd_orth)
    have hq_sub : -(inner ℂ (u - ψ) (B (u - ψ))).re ≤ R * ‖u - ψ‖ ^ 2 :=
      (neg_le_abs _).trans (hquad (u - ψ) hsub_orth)
    have hpar : ‖u + ψ‖ ^ 2 + ‖u - ψ‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖ψ‖ ^ 2) := by
      have hp := parallelogram_law_with_norm (𝕜 := ℂ) u ψ
      nlinarith [hp]
    have hu_norm : ‖u‖ = ‖ψ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
      exact div_mul_cancel₀ ‖ψ‖ (ne_of_gt hBpos)
    have huBψ : (inner ℂ u (B ψ)).re = ‖ψ‖ * ‖B ψ‖ := by
      have hbb : (inner ℂ (B ψ) (B ψ)).re = ‖B ψ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [show u = (s : ℂ) • B ψ from rfl, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul, hbb, sq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hBpos)]
    rw [hu_norm] at hpar
    have hRpar : R * ‖u + ψ‖ ^ 2 + R * ‖u - ψ‖ ^ 2 = 4 * R * ‖ψ‖ ^ 2 := by
      linear_combination R * hpar
    have hcomb : 4 * (‖ψ‖ * ‖B ψ‖) ≤ 4 * R * ‖ψ‖ ^ 2 := by
      linarith [hpol, hq_add, hq_sub, hRpar, huBψ]
    nlinarith [hcomb, hψpos]

theorem richardsonFilterCLM_norm_le_orthogonal {L q : ℕ} {H : Operator L q}
    {Ω ψ : State L q} {E₀ Δ E_max : ℝ}
    (hH : H.IsHermitian) (heigen : asMap H Ω = (E₀ : ℂ) • Ω)
    (hgap : FullSystemGap H Ω E₀ Δ) (hΔ : 0 < Δ)
    (hmax : ∀ φ : State L q, (inner ℂ φ (asMap H φ)).re ≤ E_max * ‖φ‖ ^ 2)
    (hceil : E₀ + Δ ≤ E_max) (horth : inner ℂ Ω ψ = 0) :
    ‖richardsonFilterCLM H E₀ Δ E_max ψ‖ ≤ richardsonRatio E₀ Δ E_max * ‖ψ‖ := by
  have hr := (richardsonRatio_bounds hΔ hceil).1
  apply symmetric_norm_le_of_quad_on_orthogonal (richardsonFilterCLM H E₀ Δ E_max) Ω
    (richardsonRatio E₀ Δ E_max) hr
    (affineFilterStepCLM_isSymmetric hH _ _)
    (fun x hx => affineFilterStepCLM_orthogonal_invariant _ hH heigen hx)
    ?_ ψ horth
  intro φ hφ
  obtain ⟨hlow, hhigh⟩ := orthogonal_rayleigh_interval hgap hmax hφ
  have hden_pos : 0 < richardsonCenter E₀ Δ E_max - E₀ := by
    unfold richardsonCenter
    linarith
  have hq : (inner ℂ φ (richardsonFilterCLM H E₀ Δ E_max φ)).re =
      (richardsonCenter E₀ Δ E_max - E₀)⁻¹ *
        (richardsonCenter E₀ Δ E_max * ‖φ‖ ^ 2 - (inner ℂ φ (asMap H φ)).re) := by
    simp only [richardsonFilterCLM, affineFilterStepCLM, smul_apply,
      sub_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_sub_right, inner_self_eq_norm_sq_to_K]
    change (((richardsonCenter E₀ Δ E_max - E₀)⁻¹ : ℝ) *
      ((richardsonCenter E₀ Δ E_max : ℂ) * (‖φ‖ : ℂ) ^ 2 - inner ℂ φ (asMap H φ))).re = _
    rw [Complex.re_ofReal_mul]
    congr 1
    norm_cast
  rw [hq, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  have habs : |richardsonCenter E₀ Δ E_max * ‖φ‖ ^ 2 - (inner ℂ φ (asMap H φ)).re| ≤
      ((E_max - E₀ - Δ) / 2) * ‖φ‖ ^ 2 := by
    rw [abs_le]
    unfold richardsonCenter
    constructor <;> linarith
  calc
    (richardsonCenter E₀ Δ E_max - E₀)⁻¹ *
        |richardsonCenter E₀ Δ E_max * ‖φ‖ ^ 2 - (inner ℂ φ (asMap H φ)).re|
      ≤ (richardsonCenter E₀ Δ E_max - E₀)⁻¹ * (((E_max - E₀ - Δ) / 2) * ‖φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hden_pos.le)
    _ = richardsonRatio E₀ Δ E_max * ‖φ‖ ^ 2 := by
        have hden_eq : richardsonCenter E₀ Δ E_max - E₀ = (E_max - E₀ + Δ) / 2 := by
          unfold richardsonCenter
          ring
        have hrat : ((E_max - E₀ + Δ) / 2)⁻¹ * ((E_max - E₀ - Δ) / 2) =
            richardsonRatio E₀ Δ E_max := by
          unfold richardsonRatio
          rw [inv_eq_one_div, div_mul_div_comm, div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [hden_eq, ← mul_assoc, hrat]

theorem richardsonFilterCLM_pow_norm_le_orthogonal {L q : ℕ} {H : Operator L q}
    {Ω ψ : State L q} {E₀ Δ E_max : ℝ}
    (hH : H.IsHermitian) (heigen : asMap H Ω = (E₀ : ℂ) • Ω)
    (hgap : FullSystemGap H Ω E₀ Δ) (hΔ : 0 < Δ)
    (hmax : ∀ φ : State L q, (inner ℂ φ (asMap H φ)).re ≤ E_max * ‖φ‖ ^ 2)
    (hceil : E₀ + Δ ≤ E_max) (m : ℕ) (horth : inner ℂ Ω ψ = 0) :
    ‖(richardsonFilterCLM H E₀ Δ E_max ^ m) ψ‖ ≤
      (richardsonRatio E₀ Δ E_max) ^ m * ‖ψ‖ := by
  have hr := (richardsonRatio_bounds hΔ hceil).1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change ‖richardsonFilterCLM H E₀ Δ E_max ((richardsonFilterCLM H E₀ Δ E_max ^ m) ψ)‖ ≤
      (richardsonRatio E₀ Δ E_max) ^ (m + 1) * ‖ψ‖
    have hm_orth := richardsonFilterCLM_pow_orthogonal_invariant
      (Δ := Δ) (E_max := E_max) hH heigen horth m
    calc
      ‖richardsonFilterCLM H E₀ Δ E_max ((richardsonFilterCLM H E₀ Δ E_max ^ m) ψ)‖
        ≤ richardsonRatio E₀ Δ E_max * ‖(richardsonFilterCLM H E₀ Δ E_max ^ m) ψ‖ :=
          richardsonFilterCLM_norm_le_orthogonal hH heigen hgap hΔ hmax hceil hm_orth
      _ ≤ richardsonRatio E₀ Δ E_max * ((richardsonRatio E₀ Δ E_max) ^ m * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left ih hr
      _ = (richardsonRatio E₀ Δ E_max) ^ (m + 1) * ‖ψ‖ := by
          rw [pow_succ']
          ring

theorem richardsonFilterCLM_ground_projection_error {L q : ℕ} {H : Operator L q}
    {Ω : State L q} {E₀ Δ E_max : ℝ}
    (hH : H.IsHermitian) (hground : UniqueGround H Ω E₀)
    (hgap : FullSystemGap H Ω E₀ Δ) (hΔ : 0 < Δ)
    (hmax : ∀ ψ : State L q, (inner ℂ ψ (asMap H ψ)).re ≤ E_max * ‖ψ‖ ^ 2)
    (hceil : E₀ + Δ ≤ E_max) (φ : State L q) (m : ℕ) :
    ‖(richardsonFilterCLM H E₀ Δ E_max ^ m) φ - (inner ℂ Ω φ) • Ω‖ ≤
      (richardsonRatio E₀ Δ E_max) ^ m * ‖φ - (inner ℂ Ω φ) • Ω‖ ∧
    0 ≤ richardsonRatio E₀ Δ E_max ∧ richardsonRatio E₀ Δ E_max < 1 := by
  let α : ℂ := inner ℂ Ω φ
  have horth : inner ℂ Ω (φ - α • Ω) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hground.1]
    simp [α]
  have hfix := (richardsonFilterCLM_pow_ground hground.2.1 hΔ hceil m).1
  have hdecomp : (richardsonFilterCLM H E₀ Δ E_max ^ m) φ - α • Ω =
      (richardsonFilterCLM H E₀ Δ E_max ^ m) (φ - α • Ω) := by
    rw [map_sub, map_smul, hfix]
  rw [hdecomp]
  exact ⟨richardsonFilterCLM_pow_norm_le_orthogonal hH hground.2.1 hgap hΔ hmax hceil m horth,
    richardsonRatio_bounds hΔ hceil⟩

theorem grid_richardson_projection_error {L q : ℕ} {J E₀ Δ : ℝ}
    {hv : Vertex L → Operator L q} {he : Edge L → Operator L q} {Ω : State L q}
    (hL : 1 ≤ L) (hq : 2 ≤ q) (hH : IsGridHamiltonian J hv he)
    (hground : UniqueGround (Hamiltonian hv he) Ω E₀)
    (hgap : FullSystemGap (Hamiltonian hv he) Ω E₀ Δ) (hΔ : 0 < Δ)
    (φ : State L q) (m : ℕ) :
    ‖(richardsonFilterCLM (Hamiltonian hv he) E₀ Δ ((3 * (L : ℝ) ^ 2) * J) ^ m) φ -
        (inner ℂ Ω φ) • Ω‖ ≤
      (richardsonRatio E₀ Δ ((3 * (L : ℝ) ^ 2) * J)) ^ m * ‖φ - (inner ℂ Ω φ) • Ω‖ ∧
    0 ≤ richardsonRatio E₀ Δ ((3 * (L : ℝ) ^ 2) * J) ∧
    richardsonRatio E₀ Δ ((3 * (L : ℝ) ^ 2) * J) < 1 := by
  have hmax : ∀ ψ : State L q,
      (inner ℂ ψ (asMap (Hamiltonian hv he) ψ)).re ≤ ((3 * (L : ℝ) ^ 2) * J) * ‖ψ‖ ^ 2 :=
    fun ψ => (le_abs_self _).trans (abs_expectation_hamiltonian_le hH ψ).2
  have hceil : E₀ + Δ ≤ (3 * (L : ℝ) ^ 2) * J :=
    ground_add_gap_le_of_exists_orthogonal hgap hmax (exists_nonzero_orthogonal_grid hL hq Ω)
  exact richardsonFilterCLM_ground_projection_error hH.2.2 hground hgap hΔ hmax hceil φ m

def zeroGridConfig (L : ℕ) {q : ℕ} (hq : 2 ≤ q) : Configuration L q :=
  fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩

def singleFlipConfig {L q : ℕ} (hL : 1 ≤ L) (hq : 2 ≤ q) : Configuration L q :=
  fun v =>
    if v = (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩,
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩)
    then ⟨1, hq⟩
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩

theorem spectralStepCLM_not_richardsonRatio {L q : ℕ} (hL : 1 ≤ L) (hq : 2 ≤ q)
    {E_max : ℝ} (hE : 1 < E_max) :
    let c₀ := zeroGridConfig L hq
    let ψ_orth := productGround (singleFlipConfig hL hq)
    UniqueGround (productHamiltonian c₀) (productGround c₀) 0 ∧
    FullSystemGap (productHamiltonian c₀) (productGround c₀) 0 1 ∧
    ‖ψ_orth‖ = 1 ∧
    inner ℂ (productGround c₀) ψ_orth = 0 ∧
    ‖spectralStepCLM (productHamiltonian c₀) 0 E_max ψ_orth‖ = (E_max - 1) / E_max ∧
    ¬ (‖spectralStepCLM (productHamiltonian c₀) 0 E_max ψ_orth‖ ≤
        richardsonRatio 0 1 E_max * ‖ψ_orth‖) := by
  classical
  dsimp only
  let hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  let hq0 : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_two hq
  let v₀ : Vertex L := (⟨0, hL0⟩, ⟨0, hL0⟩)
  let c₀ := zeroGridConfig L hq
  let c₁ := singleFlipConfig hL hq
  have hc_ne : c₀ ≠ c₁ := by
    intro h
    have hv := congrFun h v₀
    simp [c₀, c₁, zeroGridConfig, singleFlipConfig, v₀] at hv
  have horth : inner ℂ (productGround c₀) (productGround c₁) = 0 := by
    simp [productGround, EuclideanSpace.inner_single_left, hc_ne]
  have hmismatch : mismatchEnergy c₀ c₁ = 1 := by
    unfold mismatchEnergy
    rw [Finset.sum_eq_single v₀]
    · simp [c₀, c₁, zeroGridConfig, singleFlipConfig, v₀]
    · intro v _ hv
      simp [c₀, c₁, zeroGridConfig, singleFlipConfig, v₀, hv]
    · intro habs
      exact (habs (Finset.mem_univ v₀)).elim
  have heig₁ : asMap (productHamiltonian c₀) (productGround c₁) = productGround c₁ := by
    ext x
    rw [asMap_productHamiltonian_apply]
    by_cases hx : x = c₁
    · subst hx
      simp [hmismatch]
    · simp [productGround, hx]
  have hstep : spectralStepCLM (productHamiltonian c₀) 0 E_max (productGround c₁) =
      (((E_max - 1) / E_max : ℝ) : ℂ) • productGround c₁ := by
    simp only [spectralStepCLM, affineFilterStepCLM, sub_zero,
      smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, heig₁]
    have hsub : (E_max : ℂ) • productGround c₁ - productGround c₁ =
        (((E_max - 1 : ℝ) : ℂ)) • productGround c₁ := by
      ext x
      simp [sub_mul]
    rw [hsub, smul_smul]
    congr 1
    push_cast
    rw [div_eq_inv_mul]
  have hEpos : 0 < E_max := by linarith [hE]
  have hfrac_nonneg : 0 ≤ (E_max - 1) / E_max := div_nonneg (by linarith [hE]) hEpos.le
  have hnorm_step : ‖spectralStepCLM (productHamiltonian c₀) 0 E_max (productGround c₁)‖ =
      (E_max - 1) / E_max := by
    rw [hstep, norm_smul, Complex.norm_real, Real.norm_of_nonneg hfrac_nonneg,
      productGround_norm, mul_one]
  have hstrict : richardsonRatio 0 1 E_max * ‖productGround c₁‖ <
      ‖spectralStepCLM (productHamiltonian c₀) 0 E_max (productGround c₁)‖ := by
    rw [productGround_norm, mul_one, hnorm_step]
    unfold richardsonRatio
    have h1 : E_max - 0 - 1 = E_max - 1 := by ring
    have h2 : E_max - 0 + 1 = E_max + 1 := by ring
    rw [h1, h2]
    exact div_lt_div_of_pos_left (by linarith) hEpos (by linarith)
  exact ⟨productHamiltonian_uniqueGround c₀, productHamiltonian_gap c₀,
    productGround_norm c₁, horth, hnorm_step, not_le.mpr hstrict⟩

def liftCutProduct {L q : ℕ} (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ)
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ) :
    Operator L q :=
  liftLocal A a * liftLocal Aᶜ b

theorem splitOperator_liftCutProduct {L q : ℕ} (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ)
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ) :
    splitOperator A (liftCutProduct A a b) = a ⊗ₖ b := by
  rw [liftCutProduct, splitOperator_mul, splitOperator_liftLocal, splitOperator_liftLocal_compl,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

def HasCutSchmidtRankLe {L q : ℕ} (A : Finset (Vertex L))
    (K : Operator L q) (D : ℕ) : Prop :=
  ∃ (a : Fin D → Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ)
    (b : Fin D → Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ),
    K = ∑ i : Fin D, liftCutProduct A (a i) (b i)

def reshuffleCutMatrix {L q : ℕ} (A : Finset (Vertex L)) (K : Operator L q) :
    Matrix (RegionConfiguration q A × RegionConfiguration q A)
      (RegionConfiguration q Aᶜ × RegionConfiguration q Aᶜ) ℂ :=
  fun p r => splitOperator A K (p.1, r.1) (p.2, r.2)

theorem reshuffleCutMatrix_rank_le_of_hasCutSchmidtRankLe {L q : ℕ}
    {A : Finset (Vertex L)} {K : Operator L q} {D : ℕ}
    (hK : HasCutSchmidtRankLe A K D) :
    (reshuffleCutMatrix A K).rank ≤ D := by
  obtain ⟨a, b, rfl⟩ := hK
  let U : Matrix (RegionConfiguration q A × RegionConfiguration q A) (Fin D) ℂ :=
    fun p i => a i p.1 p.2
  let V : Matrix (Fin D) (RegionConfiguration q Aᶜ × RegionConfiguration q Aᶜ) ℂ :=
    fun i r => b i r.1 r.2
  have hUV : reshuffleCutMatrix A (∑ i : Fin D, liftCutProduct A (a i) (b i)) = U * V := by
    ext p r
    have hsplit :
        splitOperator A (∑ i : Fin D, liftCutProduct A (a i) (b i)) (p.1, r.1) (p.2, r.2) =
          ∑ i : Fin D, splitOperator A (liftCutProduct A (a i) (b i)) (p.1, r.1) (p.2, r.2) := by
      simp [splitOperator, Matrix.submatrix_apply, Matrix.sum_apply]
    rw [reshuffleCutMatrix, hsplit, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [splitOperator_liftCutProduct]
    rfl
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin D))

def HasStateSchmidtRankLe {L q : ℕ} (A : Finset (Vertex L))
    (ψ : State L q) (D : ℕ) : Prop :=
  ∃ (U : Matrix (RegionConfiguration q A) (Fin D) ℂ)
    (V : Matrix (Fin D) (RegionConfiguration q Aᶜ) ℂ),
    coefficientMatrix ψ A = U * V

theorem hasStateSchmidtRankLe_iff_sum_vecMulVec {L q : ℕ} (A : Finset (Vertex L))
    (ψ : State L q) (D : ℕ) :
    HasStateSchmidtRankLe A ψ D ↔
      ∃ (u : Fin D → RegionConfiguration q A → ℂ)
        (v : Fin D → RegionConfiguration q Aᶜ → ℂ),
        coefficientMatrix ψ A = ∑ i : Fin D, Matrix.vecMulVec (u i) (v i) := by
  constructor
  · rintro ⟨U, V, hUV⟩
    refine ⟨fun i x => U x i, fun i z => V i z, ?_⟩
    ext x z
    simp [hUV, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  · rintro ⟨u, v, huv⟩
    let U : Matrix (RegionConfiguration q A) (Fin D) ℂ := Matrix.of (fun x i => u i x)
    let V : Matrix (Fin D) (RegionConfiguration q Aᶜ) ℂ := Matrix.of (fun i z => v i z)
    refine ⟨U, V, ?_⟩
    ext x z
    rw [huv, Matrix.sum_apply, Matrix.mul_apply]
    simp [U, V, Matrix.vecMulVec_apply]

def IsCutOperatorAGSP {L q : ℕ} (Ω : State L q) (A : Finset (Vertex L))
    (K : Operator L q) (D : ℕ) (δ : ℝ) : Prop :=
  HasCutSchmidtRankLe A K D ∧
  asMap K Ω = Ω ∧
  ∀ ψ : State L q, inner ℂ Ω ψ = 0 → ‖asMap K ψ‖ ≤ δ * ‖ψ‖

theorem isCutOperatorAGSP_of_richardson {L q : ℕ} {H K : Operator L q}
    {Ω : State L q} {E₀ Δ E_max : ℝ} {A : Finset (Vertex L)} {D m : ℕ}
    (hH : H.IsHermitian) (heigen : asMap H Ω = (E₀ : ℂ) • Ω)
    (hgap : FullSystemGap H Ω E₀ Δ) (hΔ : 0 < Δ)
    (hmax : ∀ φ : State L q, (inner ℂ φ (asMap H φ)).re ≤ E_max * ‖φ‖ ^ 2)
    (hceil : E₀ + Δ ≤ E_max)
    (hK_map : asMap K = richardsonFilterCLM H E₀ Δ E_max ^ m)
    (hK_rank : HasCutSchmidtRankLe A K D) :
    IsCutOperatorAGSP Ω A K D ((richardsonRatio E₀ Δ E_max) ^ m) := by
  refine ⟨hK_rank, ?_, ?_⟩
  · rw [hK_map]
    exact (richardsonFilterCLM_pow_ground heigen hΔ hceil m).1
  · intro ψ horth
    rw [hK_map]
    exact richardsonFilterCLM_pow_norm_le_orthogonal hH heigen hgap hΔ hmax hceil m horth

theorem asMap_mul_apply {L q : ℕ} (M N : Operator L q) (ψ : State L q) :
    asMap (M * N) ψ = asMap M (asMap N ψ) := by
  apply WithLp.ofLp_injective
  change (M * N) *ᵥ ψ.ofLp = M *ᵥ (N *ᵥ ψ.ofLp)
  exact (Matrix.mulVec_mulVec ψ.ofLp M N).symm

theorem coefficientMatrix_liftCutProduct {L q : ℕ} (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ)
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ)
    (Ω : State L q) :
    coefficientMatrix (asMap (liftCutProduct A a b) Ω) A =
      a * coefficientMatrix Ω A * b.transpose := by
  rw [liftCutProduct, asMap_mul_apply, coefficientMatrix_liftLocal,
    coefficientMatrix_liftLocal_compl, Matrix.mul_assoc]

theorem hasStateSchmidtRankLe_smul {L q : ℕ} {A : Finset (Vertex L)}
    {ψ : State L q} {D : ℕ} (z : ℂ) (h : HasStateSchmidtRankLe A ψ D) :
    HasStateSchmidtRankLe A (z • ψ) D := by
  obtain ⟨U, V, hUV⟩ := h
  refine ⟨z • U, V, ?_⟩
  ext x z'
  have hc : coefficientMatrix (z • ψ) A x z' = z * coefficientMatrix ψ A x z' := rfl
  rw [hc, hUV, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

theorem hasStateSchmidtRankLe_asMap {L q : ℕ} {A : Finset (Vertex L)}
    {K : Operator L q} {φ : State L q} {D R : ℕ}
    (hK : HasCutSchmidtRankLe A K D) (hφ : HasStateSchmidtRankLe A φ R) :
    HasStateSchmidtRankLe A (asMap K φ) (D * R) := by
  classical
  obtain ⟨a, b, rfl⟩ := hK
  obtain ⟨U₀, V₀, hUV₀⟩ := hφ
  let U : Matrix (RegionConfiguration q A) (Fin (D * R)) ℂ :=
    fun x k => (a (finProdFinEquiv.symm k).1 * U₀) x (finProdFinEquiv.symm k).2
  let V : Matrix (Fin (D * R)) (RegionConfiguration q Aᶜ) ℂ :=
    fun k z => (V₀ * (b (finProdFinEquiv.symm k).1).transpose) (finProdFinEquiv.symm k).2 z
  refine ⟨U, V, ?_⟩
  have hsum_apply :
      coefficientMatrix (asMap (∑ i : Fin D, liftCutProduct A (a i) (b i)) φ) A =
        ∑ i : Fin D, coefficientMatrix (asMap (liftCutProduct A (a i) (b i)) φ) A := by
    ext x z
    simp only [coefficientMatrix, asMap_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  ext x z
  rw [hsum_apply, Matrix.sum_apply, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, U, V]
  apply Finset.sum_congr rfl
  intro i _
  have hassoc : a i * (U₀ * V₀ * (b i).transpose) =
      (a i * U₀) * (V₀ * (b i).transpose) := by
    simp only [Matrix.mul_assoc]
  rw [coefficientMatrix_liftCutProduct, hUV₀, Matrix.mul_assoc, hassoc, Matrix.mul_apply]

theorem hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one {L q : ℕ}
    {A : Finset (Vertex L)} {K : Operator L q} {φ : State L q} {D : ℕ}
    (hK : HasCutSchmidtRankLe A K D) (hφ : HasStateSchmidtRankLe A φ 1) :
    HasStateSchmidtRankLe A (asMap K φ) D := by
  simpa only [Nat.mul_one] using hasStateSchmidtRankLe_asMap hK hφ

theorem hasStateSchmidtRankLe_one_regionProductState {L q : ℕ}
    (A : Finset (Vertex L)) (ψ : Ket (RegionConfiguration q A))
    (ξ : Ket (RegionConfiguration q Aᶜ)) :
    HasStateSchmidtRankLe A (regionProductState A ψ ξ) 1 := by
  rw [hasStateSchmidtRankLe_iff_sum_vecMulVec]
  refine ⟨fun _ => ψ.vec, fun _ => ξ.vec, ?_⟩
  ext x z
  rw [Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton]
  change (ψ.prod ξ).vec ((configurationEquiv A).symm (configurationEquiv A (x, z))) =
    Matrix.vecMulVec ψ.vec ξ.vec x z
  rw [Equiv.symm_apply_apply]
  rfl

theorem hasStateSchmidtRankLe_one_productGround {L q : ℕ}
    (A : Finset (Vertex L)) (c : Configuration L q) :
    HasStateSchmidtRankLe A (productGround c) 1 := by
  classical
  rw [hasStateSchmidtRankLe_iff_sum_vecMulVec]
  refine ⟨fun _ x => if x = ((configurationEquiv A).symm c).1 then 1 else 0,
    fun _ z => if z = ((configurationEquiv A).symm c).2 then 1 else 0, ?_⟩
  ext x z
  rw [Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.vecMulVec_apply]
  change productGround c (configurationEquiv A (x, z)) = _
  have hval : productGround c (configurationEquiv A (x, z)) =
      if configurationEquiv A (x, z) = c then (1 : ℂ) else 0 := by
    by_cases h : configurationEquiv A (x, z) = c <;> simp [productGround, h]
  have heq : (configurationEquiv A (x, z) = c) ↔
      (x = ((configurationEquiv A).symm c).1 ∧ z = ((configurationEquiv A).symm c).2) := by
    rw [← (configurationEquiv A).symm.injective.eq_iff, Equiv.symm_apply_apply, Prod.ext_iff]
  rw [hval]
  simp only [heq]
  by_cases hx : x = ((configurationEquiv A).symm c).1 <;>
    by_cases hz : z = ((configurationEquiv A).symm c).2 <;>
    simp [hx, hz]

theorem hasStateSchmidtRankLe_of_cutSchmidtRank_product {L q : ℕ}
    (A : Finset (Vertex L)) (K : Operator L q) (D : ℕ)
    (ψ : Ket (RegionConfiguration q A)) (ξ : Ket (RegionConfiguration q Aᶜ))
    (hK : HasCutSchmidtRankLe A K D) :
    HasStateSchmidtRankLe A (asMap K (regionProductState A ψ ξ)) D :=
  hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one hK
    (hasStateSchmidtRankLe_one_regionProductState A ψ ξ)

theorem one_le_of_norm_eq_one_of_hasStateSchmidtRankLe {L q : ℕ}
    {A : Finset (Vertex L)} {Ω : State L q} {D : ℕ}
    (hΩ : ‖Ω‖ = 1) (hrank : HasStateSchmidtRankLe A Ω D) :
    1 ≤ D := by
  by_contra hD0
  have h0 : D = 0 := by omega
  subst h0
  obtain ⟨U, V, hUV⟩ := hrank
  have hcoeff0 : coefficientMatrix Ω A = 0 := by
    ext x z
    rw [hUV, Matrix.mul_apply]
    simp
  have htr := reducedDensity_trace_re Ω A
  rw [reducedDensity, hcoeff0] at htr
  simp [hΩ] at htr

theorem vonNeumannEntropy_le_log_matrixRank {L q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω A ≤ Real.log (coefficientMatrix Ω A).rank := by
  classical
  let hM := reducedDensity_isHermitian Ω A
  let hpsd := reducedDensity_posSemidef Ω A
  let ev := hM.eigenvalues
  let S := Finset.univ.filter (fun i => ev i ≠ 0)
  have hev_nonneg : ∀ i, 0 ≤ ev i := fun i => hpsd.eigenvalues_nonneg i
  have hsum_all : ∑ i, ev i = 1 := by
    have htr_c : (reducedDensity Ω A).trace = ∑ i, (ev i : ℂ) := hM.trace_eq_sum_eigenvalues
    have htr_re := congrArg Complex.re htr_c
    rw [reducedDensity_trace_re Ω A, hΩ, one_pow, Complex.re_sum] at htr_re
    simpa using htr_re.symm
  have hsum_S : ∑ i ∈ S, ev i = 1 := by
    rw [← hsum_all]
    exact Finset.sum_filter_ne_zero _
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hS_pos : 0 < (S.card : ℝ) := by exact_mod_cast hS_nonempty.card_pos
  have hent_S : vonNeumannEntropy Ω A = ∑ i ∈ S, Real.negMulLog (ev i) := by
    unfold vonNeumannEntropy
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hiz : ev i = 0 := by simpa [S] using hi
    simp [ev, hiz]
  have hjensen := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
    (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := ev)
    (fun _ _ => inv_nonneg.mpr hS_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hS_pos)])
    (fun i _ => Set.mem_Ici.mpr (hev_nonneg i))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one] at hjensen
  have hent_le_S : vonNeumannEntropy Ω A ≤ Real.log S.card := by
    rw [hent_S]
    have hmul := mul_le_mul_of_nonneg_left hjensen hS_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hS_pos), one_mul] at hmul
    have hrhs : (S.card : ℝ) * Real.negMulLog (S.card : ℝ)⁻¹ = Real.log S.card := by
      unfold Real.negMulLog
      rw [Real.log_inv]
      field_simp [ne_of_gt hS_pos]
    exact hmul.trans_eq hrhs
  have hS_eq_rank : S.card = (coefficientMatrix Ω A).rank := by
    have h1 : (reducedDensity Ω A).rank = Fintype.card {i // ev i ≠ 0} :=
      hM.rank_eq_card_non_zero_eigs
    have h2 : (reducedDensity Ω A).rank = (coefficientMatrix Ω A).rank :=
      Matrix.rank_self_mul_conjTranspose (coefficientMatrix Ω A)
    have h3 : Fintype.card {i // ev i ≠ 0} = S.card := Fintype.card_subtype (fun i => ev i ≠ 0)
    omega
  simpa only [hS_eq_rank] using hent_le_S

theorem vonNeumannEntropy_le_log_cutRank {L q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (D : ℕ)
    (hrank : HasStateSchmidtRankLe A Ω D) :
    vonNeumannEntropy Ω A ≤ Real.log D := by
  obtain ⟨U, V, hUV⟩ := hrank
  have hmrank : (coefficientMatrix Ω A).rank ≤ D := by
    rw [hUV]
    exact (Matrix.rank_mul_le_left U V).trans
      ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin D))
  have hpos_rank : 0 < ((coefficientMatrix Ω A).rank : ℝ) := by
    by_contra hle
    have hz : (coefficientMatrix Ω A).rank = 0 := by
      have : (coefficientMatrix Ω A).rank ≤ 0 := by exact_mod_cast not_lt.mp hle
      omega
    have hM := reducedDensity_isHermitian Ω A
    have hcard0 : Fintype.card {i // hM.eigenvalues i ≠ 0} = 0 := by
      rw [← hM.rank_eq_card_non_zero_eigs, reducedDensity, Matrix.rank_self_mul_conjTranspose, hz]
    have hall0 : ∀ i, hM.eigenvalues i = 0 := by
      intro i
      by_contra hne
      have : 0 < Fintype.card {j // hM.eigenvalues j ≠ 0} :=
        Fintype.card_pos_iff.mpr ⟨⟨i, hne⟩⟩
      omega
    have htr := congrArg Complex.re hM.trace_eq_sum_eigenvalues
    rw [reducedDensity_trace_re Ω A, hΩ, one_pow] at htr
    simp [hall0] at htr
  exact (vonNeumannEntropy_le_log_matrixRank Ω hΩ A).trans
    (Real.log_le_log hpos_rank (by exact_mod_cast hmrank))

theorem exists_computational_ket_overlap_ge {L q : ℕ} {Ω : State L q}
    (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    ∃ c : Configuration L q,
      ‖productGround c‖ = 1 ∧
      HasStateSchmidtRankLe A (productGround c) 1 ∧
      Real.sqrt ((q ^ (L ^ 2) : ℝ)⁻¹) ≤ ‖inner ℂ Ω (productGround c)‖ ∧
      inner ℂ Ω (productGround c) ≠ 0 := by
  classical
  have hsum : ∑ c : Configuration L q, ‖inner ℂ Ω (productGround c)‖ ^ 2 = 1 := by
    have hnorm_eq : ∀ c : Configuration L q, ‖inner ℂ Ω (productGround c)‖ = ‖Ω c‖ := by
      intro c
      simp [productGround, EuclideanSpace.inner_single_right]
    simp_rw [hnorm_eq]
    rw [← EuclideanSpace.norm_sq_eq Ω, hΩ, one_pow]
  have hcard : Fintype.card (Configuration L q) = q ^ (L ^ 2) := by
    change Fintype.card (Vertex L → Fin q) = q ^ (L ^ 2)
    rw [Fintype.card_fun, card_vertex, Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Configuration L q)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  have hcard_pos : 0 < (q ^ (L ^ 2) : ℝ) := by
    have hpos_nat : 0 < q ^ (L ^ 2) := hcard ▸ huniv.card_pos
    exact_mod_cast hpos_nat
  have hex : ∃ c : Configuration L q,
      (q ^ (L ^ 2) : ℝ)⁻¹ ≤ ‖inner ℂ Ω (productGround c)‖ ^ 2 := by
    by_contra hall
    simp only [not_exists, not_le] at hall
    have hlt : ∑ c ∈ (Finset.univ : Finset (Configuration L q)),
        ‖inner ℂ Ω (productGround c)‖ ^ 2 <
        ∑ _c ∈ (Finset.univ : Finset (Configuration L q)), (q ^ (L ^ 2) : ℝ)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty huniv (fun c _ => hall c)
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ (ne_of_gt hcard_pos)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex
  have hsqrt : Real.sqrt ((q ^ (L ^ 2) : ℝ)⁻¹) ≤ ‖inner ℂ Ω (productGround c)‖ := by
    calc
      Real.sqrt ((q ^ (L ^ 2) : ℝ)⁻¹) ≤ Real.sqrt (‖inner ℂ Ω (productGround c)‖ ^ 2) :=
        Real.sqrt_le_sqrt hc
      _ = ‖inner ℂ Ω (productGround c)‖ := Real.sqrt_sq (norm_nonneg _)
  have hpos_sqrt : 0 < Real.sqrt ((q ^ (L ^ 2) : ℝ)⁻¹) :=
    Real.sqrt_pos.mpr (inv_pos.mpr hcard_pos)
  have hne : inner ℂ Ω (productGround c) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsqrt
    linarith
  exact ⟨c, productGround_norm c, hasStateSchmidtRankLe_one_productGround A c, hsqrt, hne⟩

theorem asMap_eq_inner_smul_of_zero_error_cutAGSP {L q : ℕ}
    {Ω : State L q} {A : Finset (Vertex L)} {K : Operator L q} {D : ℕ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D 0) (φ : State L q) :
    asMap K φ = (inner ℂ Ω φ) • Ω := by
  let α : ℂ := inner ℂ Ω φ
  have horth : inner ℂ Ω (φ - α • Ω) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp [α]
  have hk_kill : asMap K (φ - α • Ω) = 0 := by
    have hn := hagsp.2.2 (φ - α • Ω) horth
    simp only [zero_mul, norm_le_zero_iff] at hn
    exact hn
  have hsub : asMap K φ - α • Ω = 0 := by
    rw [← hagsp.2.1, ← map_smul, ← map_sub]
    exact hk_kill
  exact sub_eq_zero.mp hsub

theorem hasStateSchmidtRankLe_of_zero_error_cutAGSP {L q : ℕ}
    {Ω : State L q} {A : Finset (Vertex L)} {K : Operator L q} {D : ℕ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D 0) :
    HasStateSchmidtRankLe A Ω D := by
  obtain ⟨c, _, hrank_c, _, hc_ne⟩ := exists_computational_ket_overlap_ge hΩ A
  have hK := asMap_eq_inner_smul_of_zero_error_cutAGSP hΩ hagsp (productGround c)
  have hΩ_eq : Ω = (inner ℂ Ω (productGround c))⁻¹ • asMap K (productGround c) := by
    rw [hK, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [hΩ_eq]
  exact hasStateSchmidtRankLe_smul _
    (hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one hagsp.1 hrank_c)

private theorem log_le_boundary_of_pow_le {L : ℕ} {A : Finset (Vertex L)}
    {D d_cut k : ℕ} (hD_pos : 1 ≤ D) (hent : ℝ)
    (hle : hent ≤ Real.log D) (hD : D ≤ d_cut ^ k) (hk : (k : ℝ) ≤ boundary A) :
    hent ≤ Real.log d_cut * boundary A := by
  by_cases hd0 : d_cut = 0
  · subst hd0
    cases k with
    | zero =>
      have hD1 : D = 1 := by simp at hD; omega
      subst hD1
      simpa using hle
    | succ k' =>
      simp [pow_succ] at hD
      omega
  · have hd1 : 1 ≤ d_cut := Nat.pos_of_ne_zero hd0
    have hlog_nonneg : 0 ≤ Real.log d_cut := Real.log_nonneg (by exact_mod_cast hd1)
    have hlog_pow : Real.log D ≤ (k : ℝ) * Real.log d_cut := by
      calc
        Real.log D ≤ Real.log ((d_cut ^ k : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hD_pos) (by exact_mod_cast hD)
        _ = (k : ℝ) * Real.log d_cut := by simp [Real.log_pow]
    calc
      hent ≤ Real.log D := hle
      _ ≤ (k : ℝ) * Real.log d_cut := hlog_pow
      _ ≤ boundary A * Real.log d_cut := mul_le_mul_of_nonneg_right hk hlog_nonneg
      _ = Real.log d_cut * boundary A := mul_comm _ _

theorem vonNeumannEntropy_le_boundary_of_zero_error_cutAGSP {L q : ℕ}
    {Ω : State L q} {A : Finset (Vertex L)} {K : Operator L q}
    {D d_cut k : ℕ}
    (hΩ : ‖Ω‖ = 1)
    (hagsp : IsCutOperatorAGSP Ω A K D 0)
    (hD : D ≤ d_cut ^ k)
    (hk : (k : ℝ) ≤ boundary A) :
    vonNeumannEntropy Ω A ≤ Real.log d_cut * boundary A := by
  have hrank := hasStateSchmidtRankLe_of_zero_error_cutAGSP hΩ hagsp
  have hD_pos := one_le_of_norm_eq_one_of_hasStateSchmidtRankLe hΩ hrank
  exact log_le_boundary_of_pow_le hD_pos _
    (vonNeumannEntropy_le_log_cutRank Ω hΩ A D hrank) hD hk

theorem vonNeumannEntropy_le_boundary_of_cutSchmidtRank_le {L q : ℕ}
    {Ω : State L q} {A : Finset (Vertex L)} {K : Operator L q}
    {D d_cut k : ℕ} {ψ : Ket (RegionConfiguration q A)}
    {ξ : Ket (RegionConfiguration q Aᶜ)}
    (hΩ : ‖Ω‖ = 1) (hK : HasCutSchmidtRankLe A K D)
    (hprep : asMap K (regionProductState A ψ ξ) = Ω)
    (hD : D ≤ d_cut ^ k) (hk : (k : ℝ) ≤ boundary A) :
    vonNeumannEntropy Ω A ≤ Real.log d_cut * boundary A := by
  have hrank : HasStateSchmidtRankLe A Ω D := by
    rw [← hprep]
    exact hasStateSchmidtRankLe_of_cutSchmidtRank_product A K D ψ ξ hK
  have hD_pos := one_le_of_norm_eq_one_of_hasStateSchmidtRankLe hΩ hrank
  exact log_le_boundary_of_pow_le hD_pos _
    (vonNeumannEntropy_le_log_cutRank Ω hΩ A D hrank) hD hk

theorem agsp_seed_state_approx {L q : ℕ} {Ω φ : State L q}
    {A : Finset (Vertex L)} {K : Operator L q} {D : ℕ} {δ : ℝ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D δ) (hδ : 0 ≤ δ)
    (hφ : HasStateSchmidtRankLe A φ 1) (hc : inner ℂ Ω φ ≠ 0) :
    let c := inner ℂ Ω φ
    let ψ := c⁻¹ • asMap K φ
    HasStateSchmidtRankLe A ψ D ∧
    ‖ψ - Ω‖ ≤ δ * Real.sqrt (‖φ‖ ^ 2 - ‖c‖ ^ 2) / ‖c‖ ∧
    ‖ψ - Ω‖ ≤ δ * ‖φ‖ / ‖c‖ := by
  dsimp only
  let c : ℂ := inner ℂ Ω φ
  let ψ : State L q := c⁻¹ • asMap K φ
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hrank_ψ : HasStateSchmidtRankLe A ψ D :=
    hasStateSchmidtRankLe_smul c⁻¹
      (hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one hagsp.1 hφ)
  have horth : inner ℂ Ω (φ - c • Ω) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp [c]
  have horth_cΩ : inner ℂ (c • Ω) (φ - c • Ω) = 0 := by
    rw [inner_smul_left, horth, mul_zero]
  have hpyth : ‖φ‖ ^ 2 = ‖c‖ ^ 2 + ‖φ - c • Ω‖ ^ 2 := by
    have hsum : c • Ω + (φ - c • Ω) = φ := add_sub_cancel _ _
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • Ω) (φ - c • Ω) horth_cΩ
    rw [hsum, norm_smul, hΩ, mul_one] at hp
    linarith
  have hnorm_orth_eq : ‖φ - c • Ω‖ = Real.sqrt (‖φ‖ ^ 2 - ‖c‖ ^ 2) := by
    have hsq : ‖φ - c • Ω‖ ^ 2 = ‖φ‖ ^ 2 - ‖c‖ ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_orth_le : Real.sqrt (‖φ‖ ^ 2 - ‖c‖ ^ 2) ≤ ‖φ‖ := by
    rw [← hnorm_orth_eq]
    nlinarith [norm_nonneg (φ - c • Ω), norm_nonneg φ, sq_nonneg ‖c‖]
  have hdiff : ψ - Ω = c⁻¹ • asMap K (φ - c • Ω) := by
    rw [map_sub, map_smul, hagsp.2.1, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have herr_tight : ‖ψ - Ω‖ ≤ δ * Real.sqrt (‖φ‖ ^ 2 - ‖c‖ ^ 2) / ‖c‖ := by
    rw [hdiff, norm_smul, norm_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (hnorm_orth_eq ▸ hagsp.2.2 (φ - c • Ω) horth) (inv_nonneg.mpr hc_pos.le)
  have herr_simple : ‖ψ - Ω‖ ≤ δ * ‖φ‖ / ‖c‖ :=
    herr_tight.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm_orth_le hδ) hc_pos.le)
  exact ⟨hrank_ψ, herr_tight, herr_simple⟩

theorem agsp_normalized_state_approx {L q : ℕ} {Ω φ : State L q}
    {A : Finset (Vertex L)} {K : Operator L q} {D : ℕ} {δ : ℝ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D δ) (hδ : 0 ≤ δ)
    (hφ : HasStateSchmidtRankLe A φ 1) (hc : inner ℂ Ω φ ≠ 0)
    (hsmall : δ * ‖φ‖ / ‖inner ℂ Ω φ‖ < 1) :
    let c := inner ℂ Ω φ
    let ψ := c⁻¹ • asMap K φ
    let ψ_hat := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    ‖ψ_hat‖ = 1 ∧
    HasStateSchmidtRankLe A ψ_hat D ∧
    vonNeumannEntropy ψ_hat A ≤ Real.log D ∧
    ‖ψ_hat - Ω‖ ≤ 2 * (δ * ‖φ‖ / ‖c‖) := by
  dsimp only
  let c := inner ℂ Ω φ
  let ψ := c⁻¹ • asMap K φ
  let ε := δ * ‖φ‖ / ‖c‖
  obtain ⟨hrank_ψ, _, herr⟩ := agsp_seed_state_approx hΩ hagsp hδ hφ hc
  change HasStateSchmidtRankLe A ψ D at hrank_ψ
  change ‖ψ - Ω‖ ≤ ε at herr
  have hnorm_tri : ‖Ω‖ - ‖ψ - Ω‖ ≤ ‖ψ‖ := by
    have ht := norm_add_le (Ω - ψ) ψ
    rw [sub_add_cancel, norm_sub_rev] at ht
    linarith
  have hψ_pos : 0 < ‖ψ‖ := by linarith [hΩ, herr, hsmall]
  let ψ_hat : State L q := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  have hnorm_hat : ‖ψ_hat‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hψ_pos.le),
      inv_mul_cancel₀ (ne_of_gt hψ_pos)]
  have hrank_hat : HasStateSchmidtRankLe A ψ_hat D :=
    hasStateSchmidtRankLe_smul _ hrank_ψ
  have hent_hat : vonNeumannEntropy ψ_hat A ≤ Real.log D :=
    vonNeumannEntropy_le_log_cutRank ψ_hat hnorm_hat A D hrank_hat
  have hhat_sub_ψ : ‖ψ_hat - ψ‖ = |1 - ‖ψ‖| := by
    have hrew : ψ_hat - ψ = (((‖ψ‖⁻¹ - 1 : ℝ) : ℂ)) • ψ := by
      ext x
      simp [ψ_hat, sub_mul]
    calc
      ‖ψ_hat - ψ‖ = |‖ψ‖⁻¹ - 1| * |‖ψ‖| := by
        rw [hrew, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ_pos]
      _ = |(‖ψ‖⁻¹ - 1) * ‖ψ‖| := (abs_mul _ _).symm
      _ = |1 - ‖ψ‖| := by rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hψ_pos), one_mul]
  have habs_norm : |1 - ‖ψ‖| ≤ ‖ψ - Ω‖ := by
    rw [← hΩ, abs_sub_comm]
    exact abs_norm_sub_norm_le ψ Ω
  have hhat_err : ‖ψ_hat - Ω‖ ≤ 2 * ε := by
    calc
      ‖ψ_hat - Ω‖ = ‖(ψ_hat - ψ) + (ψ - Ω)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖ψ_hat - ψ‖ + ‖ψ - Ω‖ := norm_add_le _ _
      _ = |1 - ‖ψ‖| + ‖ψ - Ω‖ := by rw [hhat_sub_ψ]
      _ ≤ ‖ψ - Ω‖ + ‖ψ - Ω‖ := add_le_add habs_norm le_rfl
      _ ≤ 2 * ε := by linarith
  exact ⟨hnorm_hat, hrank_hat, hent_hat, hhat_err⟩

private theorem two_mul_negMulLog_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * Real.negMulLog s ≤ 1 := by
  have he_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he_pos : 0 ≤ Real.exp 1 * s := mul_nonneg (Real.exp_pos 1).le hs0
  have hbound := Real.negMulLog_le_one_sub_self he_pos
  rw [Real.negMulLog_mul, Real.negMulLog, Real.log_exp, mul_one] at hbound
  have hexp_bound : Real.exp 1 * Real.negMulLog s ≤ 1 := by linarith
  have hnonneg : 0 ≤ Real.negMulLog s := Real.negMulLog_nonneg hs0 hs1
  calc
    2 * Real.negMulLog s ≤ Real.exp 1 * Real.negMulLog s :=
      mul_le_mul_of_nonneg_right he_ge_two hnonneg
    _ ≤ 1 := hexp_bound

private theorem abs_negMulLog_sq_sub_le {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |Real.negMulLog (a ^ 2) - Real.negMulLog (b ^ 2)| ≤ 2 * |a - b| := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow (by norm_num), Real.negMulLog_zero, zero_sub, abs_neg, zero_sub, abs_neg,
      abs_of_nonneg hb0, sq, Real.negMulLog_mul, ← two_mul, ← mul_assoc,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) (Real.negMulLog_nonneg hb0 hb1))]
    have h1 := two_mul_negMulLog_le_one hb0 hb1
    nlinarith
  · by_cases hb : b = 0
    · subst hb
      rw [zero_pow (by norm_num), Real.negMulLog_zero, sub_zero, sub_zero,
        abs_of_nonneg ha0, sq, Real.negMulLog_mul, ← two_mul, ← mul_assoc,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (Real.negMulLog_nonneg ha0 ha1))]
      have h1 := two_mul_negMulLog_le_one ha0 ha1
      nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      let g : ℝ → ℝ := fun s => 2 * s * Real.negMulLog s
      let g' : ℝ → ℝ := fun s => 4 * Real.negMulLog s - 2 * s
      have hg_eq : ∀ t : ℝ, Real.negMulLog (t ^ 2) = g t := by
        intro t
        rw [sq, Real.negMulLog_mul]
        dsimp only [g]
        ring
      have hderiv : ∀ s ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Ioc 0 1) s := by
        intro s hs
        have hs_ne : s ≠ 0 := ne_of_gt hs.1
        have hd := ((hasDerivAt_id' s).const_mul 2).mul (Real.hasDerivAt_negMulLog hs_ne)
        have hd_eq : 2 * 1 * Real.negMulLog s + 2 * s * (-Real.log s - 1) = g' s := by
          simp only [g', Real.negMulLog]
          ring
        rw [hd_eq] at hd
        exact hd.hasDerivWithinAt
      have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖g' s‖ ≤ 2 := by
        intro s hs
        rw [Real.norm_eq_abs, abs_le]
        have hupper := two_mul_negMulLog_le_one hs.1.le hs.2
        have hlower := Real.negMulLog_nonneg hs.1.le hs.2
        dsimp only [g']
        constructor <;> linarith [hs.1, hs.2]
      have hmvt := (convex_Ioc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbound ⟨hb_pos, hb1⟩ ⟨ha_pos, ha1⟩
      rw [hg_eq, hg_eq]
      simpa only [Real.norm_eq_abs] using hmvt

theorem abs_negMulLog_sub_le_two_sqrt {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.negMulLog x - Real.negMulLog y| ≤ 2 * Real.sqrt |x - y| := by
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsx1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
  have hsy1 : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt hy1
  have hlip := abs_negMulLog_sq_sub_le hsx0 hsx1 hsy0 hsy1
  rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0] at hlip
  have hsqrt_diff : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
    have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
      rw [sq_abs]
      rcases le_total x y with hxy | hyx
      · have hs_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
        have hprod : Real.sqrt x * Real.sqrt x ≤ Real.sqrt x * Real.sqrt y :=
          mul_le_mul_of_nonneg_left hs_le hsx0
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0, hprod]
      · have hs_le : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
        have hprod : Real.sqrt y * Real.sqrt y ≤ Real.sqrt x * Real.sqrt y :=
          mul_le_mul_of_nonneg_right hs_le hsy0
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0, hprod]
    calc
      |Real.sqrt x - Real.sqrt y| = Real.sqrt (|Real.sqrt x - Real.sqrt y| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt |x - y| := Real.sqrt_le_sqrt hsq
  exact hlip.trans (mul_le_mul_of_nonneg_left hsqrt_diff (by norm_num))

private theorem quad_eq_sum_eigenvalues₀ {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian) (v : EuclideanSpace ℂ d) :
    let eB := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvectorBasis finrank_euclideanSpace
    (inner ℂ v (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) B v)).re =
      ∑ j : Fin (Fintype.card d), hB.eigenvalues₀ j * ‖inner ℂ (eB j) v‖ ^ 2 ∧
    ‖v‖ ^ 2 = ∑ j : Fin (Fintype.card d), ‖inner ℂ (eB j) v‖ ^ 2 := by
  dsimp only
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let eB := hsym.eigenvectorBasis finrank_euclideanSpace
  have hv_norm : ‖v‖ ^ 2 = ∑ j : Fin (Fintype.card d), ‖inner ℂ (eB j) v‖ ^ 2 := by
    rw [← eB.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [eB.repr_apply_apply]
  have hBv : Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) B v =
      ∑ j : Fin (Fintype.card d), (inner ℂ (eB j) v * (hB.eigenvalues₀ j : ℂ)) • eB j := by
    conv_lhs => rw [← eB.sum_repr' v, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have heig : Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) B (eB j) =
        (hB.eigenvalues₀ j : ℂ) • eB j := by
      change (Matrix.toEuclideanLin B) (eB j) = (hB.eigenvalues₀ j : ℂ) • eB j
      rw [hsym.apply_eigenvectorBasis finrank_euclideanSpace j]
      ext i
      simp only [PiLp.smul_apply]
      rfl
    rw [map_smul, heig, smul_smul]
  refine ⟨?_, hv_norm⟩
  rw [hBv, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hconj : inner ℂ v (eB j) = starRingEnd ℂ (inner ℂ (eB j) v) := by
    rw [inner_conj_symm]
  rw [inner_smul_right, hconj]
  have hmul : inner ℂ (eB j) v * (hB.eigenvalues₀ j : ℂ) * starRingEnd ℂ (inner ℂ (eB j) v) =
      ((hB.eigenvalues₀ j * ‖inner ℂ (eB j) v‖ ^ 2 : ℝ) : ℂ) := by
    have hns : inner ℂ (eB j) v * starRingEnd ℂ (inner ℂ (eB j) v) =
        ((‖inner ℂ (eB j) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      inner ℂ (eB j) v * (hB.eigenvalues₀ j : ℂ) * starRingEnd ℂ (inner ℂ (eB j) v)
        = (hB.eigenvalues₀ j : ℂ) * (inner ℂ (eB j) v * starRingEnd ℂ (inner ℂ (eB j) v)) := by ring
      _ = ((hB.eigenvalues₀ j * ‖inner ℂ (eB j) v‖ ^ 2 : ℝ) : ℂ) := by
          rw [hns]
          push_cast
          ring
  rw [hmul, Complex.ofReal_re]

private theorem eigenvalues₀_sub_le_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    {M N : Matrix d d ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (k : Fin (Fintype.card d)) :
    hM.eigenvalues₀ k - hN.eigenvalues₀ k ≤ ‖M - N‖ := by
  classical
  let eM := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  let eN := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN).eigenvectorBasis finrank_euclideanSpace
  let emb : ({j : Fin (Fintype.card d) // j ≤ k} → ℂ) →ₗ[ℂ] EuclideanSpace ℂ d :=
    { toFun := fun c => ∑ j : {j // j ≤ k}, c j • eM j.val
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  let L : ({j : Fin (Fintype.card d) // j ≤ k} → ℂ) →ₗ[ℂ]
      ({j : Fin (Fintype.card d) // j < k} → ℂ) :=
    { toFun := fun c m => inner ℂ (eN m.val) (emb c)
      map_add' := fun c₁ c₂ => by ext m; simp [inner_add_right]
      map_smul' := fun r c => by ext m; simp [inner_smul_right] }
  have hcard_lt : Fintype.card {j : Fin (Fintype.card d) // j < k} <
      Fintype.card {j : Fin (Fintype.card d) // j ≤ k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_of_lt hj
    · intro heq
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ k) := by simp
      rw [← heq] at hk_mem
      simp at hk_mem
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi] at hfr
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  simp only [not_forall] at hnot_inj
  obtain ⟨c, hc_ker, hc_ne⟩ := hnot_inj
  let v := emb c
  have hrepr_v : ∀ i : Fin (Fintype.card d),
      inner ℂ (eM i) v = if hi : i ≤ k then c ⟨i, hi⟩ else 0 := by
    intro i
    simp only [v, emb, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
    have horth := orthonormal_iff_ite.mp eM.orthonormal
    by_cases hi : i ≤ k
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro j _ hji
        have hval_ne : i ≠ j.val := fun h => hji (Subtype.ext h.symm)
        simp [horth i j.val, hval_ne]
      · intro habs
        exact (habs (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j _
      have hval_ne : i ≠ j.val := fun h => hi (h ▸ j.property)
      simp [horth i j.val, hval_ne]
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hc_ne
    ext j
    have hi := hrepr_v j.val
    simp only [hv0, inner_zero_right, j.property, ↓reduceDIte] at hi
    exact hi.symm
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  obtain ⟨hqM, hnvM⟩ := quad_eq_sum_eigenvalues₀ hM v
  obtain ⟨hqN, hnvN⟩ := quad_eq_sum_eigenvalues₀ hN v
  have hM_low : hM.eigenvalues₀ k * ‖v‖ ^ 2 ≤
      (inner ℂ v (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) M v)).re := by
    rw [hqM, hnvM, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hj) (sq_nonneg _)
    · have hz : inner ℂ (eM j) v = 0 := by simp [hrepr_v j, hj]
      rw [hz]
      simp
  have hN_high : (inner ℂ v (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) N v)).re ≤
      hN.eigenvalues₀ k * ‖v‖ ^ 2 := by
    rw [hqN, hnvN, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < k
    · have hz : inner ℂ (eN j) v = 0 := congrFun hc_ker ⟨j, hj⟩
      rw [hz]
      simp
    · have hkj : k ≤ j := not_lt.mp hj
      exact mul_le_mul_of_nonneg_right (hN.eigenvalues₀_antitone hkj) (sq_nonneg _)
  let T := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (M - N)
  have hT_sub : T v = Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) M v -
      Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) N v := by
    simp only [T, map_sub, sub_apply]
  have hT_norm : ‖T‖ = ‖M - N‖ := Matrix.l2_opNorm_toEuclideanCLM (M - N)
  have hdiff_quad : (hM.eigenvalues₀ k - hN.eigenvalues₀ k) * ‖v‖ ^ 2 ≤
      (inner ℂ v (T v)).re := by
    rw [hT_sub, inner_sub_right, Complex.sub_re]
    linarith
  have hop_quad : (inner ℂ v (T v)).re ≤ ‖M - N‖ * ‖v‖ ^ 2 := by
    calc
      (inner ℂ v (T v)).re
        ≤ ‖inner ℂ v (T v)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ = ‖M - N‖ * ‖v‖ ^ 2 := by
          rw [hT_norm]
          ring
  exact le_of_mul_le_mul_right (hdiff_quad.trans hop_quad) hv_sq_pos

theorem abs_eigenvalues_sub_le_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    {M N : Matrix d d ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (i : d) :
    |hM.eigenvalues i - hN.eigenvalues i| ≤ ‖M - N‖ := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
  change |hM.eigenvalues₀ k - hN.eigenvalues₀ k| ≤ ‖M - N‖
  rw [abs_sub_le_iff]
  refine ⟨eigenvalues₀_sub_le_opNorm hM hN k, ?_⟩
  exact (eigenvalues₀_sub_le_opNorm hN hM k).trans_eq (norm_sub_rev _ _)

private theorem opNorm_matrix_le_frobenius {d : Type*} [Fintype d] [DecidableEq d]
    (D : Matrix d d ℂ) :
    ‖D‖ ≤ Real.sqrt (∑ x : d, ∑ y : d, ‖D x y‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let T := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) D
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  have hsq : ‖T v‖ ^ 2 ≤
      (∑ x : d, ∑ y : d, ‖D x y‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    have happly : (T v).ofLp x =
        inner ℂ (WithLp.toLp 2 (fun y : d => starRingEnd ℂ (D x y))) v := by
      simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    rw [happly]
    calc
      ‖inner ℂ (WithLp.toLp 2 (fun y : d => starRingEnd ℂ (D x y))) v‖ ^ 2
        ≤ (‖WithLp.toLp 2 (fun y : d => starRingEnd ℂ (D x y))‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖WithLp.toLp 2 (fun y : d => starRingEnd ℂ (D x y))‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ = (∑ y : d, ‖D x y‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp
  calc
    ‖T v‖ = Real.sqrt (‖T v‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ x : d, ∑ y : d, ‖D x y‖ ^ 2) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ x : d, ∑ y : d, ‖D x y‖ ^ 2) * ‖v‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))),
          Real.sqrt_sq (norm_nonneg _)]

private theorem frobenius_mul_sq_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) :
    (∑ x : α, ∑ y : γ, ‖(X * Y) x y‖ ^ 2) ≤
      (∑ x : α, ∑ z : β, ‖X x z‖ ^ 2) * (∑ z : β, ∑ y : γ, ‖Y z y‖ ^ 2) := by
  have hpoint : ∀ (x : α) (y : γ),
      ‖(X * Y) x y‖ ^ 2 ≤ (∑ z : β, ‖X x z‖ ^ 2) * (∑ z : β, ‖Y z y‖ ^ 2) := by
    intro x y
    have hinner : (X * Y) x y =
        inner ℂ (WithLp.toLp 2 (fun z : β => starRingEnd ℂ (X x z)))
          (WithLp.toLp 2 (fun z : β => Y z y)) := by
      simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    calc
      ‖inner ℂ (WithLp.toLp 2 (fun z : β => starRingEnd ℂ (X x z)))
          (WithLp.toLp 2 (fun z : β => Y z y))‖ ^ 2
        ≤ (‖WithLp.toLp 2 (fun z : β => starRingEnd ℂ (X x z))‖ *
            ‖WithLp.toLp 2 (fun z : β => Y z y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖WithLp.toLp 2 (fun z : β => starRingEnd ℂ (X x z))‖ ^ 2 *
            ‖WithLp.toLp 2 (fun z : β => Y z y)‖ ^ 2 := mul_pow _ _ 2
      _ = (∑ z : β, ‖X x z‖ ^ 2) * (∑ z : β, ‖Y z y‖ ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp
  calc
    ∑ x : α, ∑ y : γ, ‖(X * Y) x y‖ ^ 2
      ≤ ∑ x : α, ∑ y : γ, (∑ z : β, ‖X x z‖ ^ 2) * (∑ z : β, ‖Y z y‖ ^ 2) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hpoint x y))
    _ = (∑ x : α, ∑ z : β, ‖X x z‖ ^ 2) * (∑ y : γ, ∑ z : β, ‖Y z y‖ ^ 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
    _ = (∑ x : α, ∑ z : β, ‖X x z‖ ^ 2) * (∑ z : β, ∑ y : γ, ‖Y z y‖ ^ 2) := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset γ))]

private theorem sum_sq_coefficientMatrix {L q : ℕ} (φ : State L q) (A : Finset (Vertex L)) :
    (∑ x : RegionConfiguration q A, ∑ z : RegionConfiguration q Aᶜ,
      ‖coefficientMatrix φ A x z‖ ^ 2) = ‖φ‖ ^ 2 := by
  calc
    (∑ x : RegionConfiguration q A, ∑ z : RegionConfiguration q Aᶜ,
        ‖coefficientMatrix φ A x z‖ ^ 2)
      = ∑ p : RegionConfiguration q A × RegionConfiguration q Aᶜ,
          ‖φ (configurationEquiv A p)‖ ^ 2 :=
        (Fintype.sum_prod_type (fun p : RegionConfiguration q A × RegionConfiguration q Aᶜ =>
          ‖φ (configurationEquiv A p)‖ ^ 2)).symm
    _ = ∑ x : Configuration L q, ‖φ x‖ ^ 2 :=
        (configurationEquiv A).sum_comp (fun x : Configuration L q => ‖φ x‖ ^ 2)
    _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm

theorem opNorm_reducedDensity_sub_le {L q : ℕ}
    (Ω ψ : State L q) (A : Finset (Vertex L)) :
    ‖reducedDensity Ω A - reducedDensity ψ A‖ ≤ (‖Ω‖ + ‖ψ‖) * ‖Ω - ψ‖ := by
  classical
  let C₁ := coefficientMatrix Ω A
  let C₂ := coefficientMatrix ψ A
  have hsub_coeff : C₁ - C₂ = coefficientMatrix (Ω - ψ) A := by
    ext x z
    rfl
  have hdecomp : reducedDensity Ω A - reducedDensity ψ A =
      (C₁ - C₂) * C₁.conjTranspose + C₂ * (C₁ - C₂).conjTranspose := by
    simp only [reducedDensity, C₁, C₂, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, sub_add_sub_cancel]
  have hct_frob : ∀ M : Matrix (RegionConfiguration q A) (RegionConfiguration q Aᶜ) ℂ,
      (∑ z : RegionConfiguration q Aᶜ, ∑ y : RegionConfiguration q A,
        ‖M.conjTranspose z y‖ ^ 2) =
        ∑ y : RegionConfiguration q A, ∑ z : RegionConfiguration q Aᶜ, ‖M y z‖ ^ 2 := by
    intro M
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    simp [Matrix.conjTranspose_apply]
  have h1 : ‖(C₁ - C₂) * C₁.conjTranspose‖ ≤ ‖Ω - ψ‖ * ‖Ω‖ := by
    calc
      ‖(C₁ - C₂) * C₁.conjTranspose‖
        ≤ Real.sqrt (∑ x, ∑ y, ‖((C₁ - C₂) * C₁.conjTranspose) x y‖ ^ 2) :=
          opNorm_matrix_le_frobenius _
      _ ≤ Real.sqrt ((∑ x, ∑ z, ‖(C₁ - C₂) x z‖ ^ 2) *
            (∑ z, ∑ y, ‖C₁.conjTranspose z y‖ ^ 2)) :=
          Real.sqrt_le_sqrt (frobenius_mul_sq_le _ _)
      _ = ‖Ω - ψ‖ * ‖Ω‖ := by
          rw [hct_frob, hsub_coeff, sum_sq_coefficientMatrix (Ω - ψ) A,
            sum_sq_coefficientMatrix Ω A, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖C₂ * (C₁ - C₂).conjTranspose‖ ≤ ‖ψ‖ * ‖Ω - ψ‖ := by
    calc
      ‖C₂ * (C₁ - C₂).conjTranspose‖
        ≤ Real.sqrt (∑ x, ∑ y, ‖(C₂ * (C₁ - C₂).conjTranspose) x y‖ ^ 2) :=
          opNorm_matrix_le_frobenius _
      _ ≤ Real.sqrt ((∑ x, ∑ z, ‖C₂ x z‖ ^ 2) *
            (∑ z, ∑ y, ‖(C₁ - C₂).conjTranspose z y‖ ^ 2)) :=
          Real.sqrt_le_sqrt (frobenius_mul_sq_le _ _)
      _ = ‖ψ‖ * ‖Ω - ψ‖ := by
          rw [hct_frob, hsub_coeff, sum_sq_coefficientMatrix ψ A,
            sum_sq_coefficientMatrix (Ω - ψ) A, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hdecomp]
  calc
    ‖(C₁ - C₂) * C₁.conjTranspose + C₂ * (C₁ - C₂).conjTranspose‖
      ≤ ‖(C₁ - C₂) * C₁.conjTranspose‖ + ‖C₂ * (C₁ - C₂).conjTranspose‖ := norm_add_le _ _
    _ ≤ ‖Ω - ψ‖ * ‖Ω‖ + ‖ψ‖ * ‖Ω - ψ‖ := add_le_add h1 h2
    _ = (‖Ω‖ + ‖ψ‖) * ‖Ω - ψ‖ := by ring

theorem abs_vonNeumannEntropy_sub_le_of_state_distance {L q : ℕ}
    {Ω ψ : State L q} (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) (A : Finset (Vertex L)) :
    |vonNeumannEntropy Ω A - vonNeumannEntropy ψ A| ≤
      2 * (q ^ A.card : ℝ) * Real.sqrt (2 * ‖Ω - ψ‖) := by
  classical
  let hM₁ := reducedDensity_isHermitian Ω A
  let hM₂ := reducedDensity_isHermitian ψ A
  have hev_in_Icc : ∀ {φ : State L q} (hφ : ‖φ‖ = 1) (i : RegionConfiguration q A),
      0 ≤ (reducedDensity_isHermitian φ A).eigenvalues i ∧
      (reducedDensity_isHermitian φ A).eigenvalues i ≤ 1 := by
    intro φ hφ i
    have hnonneg : ∀ j, 0 ≤ (reducedDensity_isHermitian φ A).eigenvalues j :=
      fun j => (reducedDensity_posSemidef φ A).eigenvalues_nonneg j
    have hsum : ∑ j, (reducedDensity_isHermitian φ A).eigenvalues j = 1 := by
      have htr := congrArg Complex.re (reducedDensity_isHermitian φ A).trace_eq_sum_eigenvalues
      rw [reducedDensity_trace_re φ A, hφ, one_pow, Complex.re_sum] at htr
      simpa using htr.symm
    refine ⟨hnonneg i, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hop_le : ‖reducedDensity Ω A - reducedDensity ψ A‖ ≤ 2 * ‖Ω - ψ‖ := by
    have h := opNorm_reducedDensity_sub_le Ω ψ A
    rw [hΩ, hψ] at h
    linarith
  have hcard : Fintype.card (RegionConfiguration q A) = q ^ A.card := by
    change Fintype.card ({v // v ∈ A} → Fin q) = q ^ A.card
    simp
  calc
    |vonNeumannEntropy Ω A - vonNeumannEntropy ψ A|
      = |(∑ i, Real.negMulLog (hM₁.eigenvalues i)) -
          (∑ i, Real.negMulLog (hM₂.eigenvalues i))| := rfl
    _ = |∑ i : RegionConfiguration q A,
          (Real.negMulLog (hM₁.eigenvalues i) - Real.negMulLog (hM₂.eigenvalues i))| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : RegionConfiguration q A,
          |Real.negMulLog (hM₁.eigenvalues i) - Real.negMulLog (hM₂.eigenvalues i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : RegionConfiguration q A, 2 * Real.sqrt (2 * ‖Ω - ψ‖) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨h1_0, h1_1⟩ := hev_in_Icc hΩ i
        obtain ⟨h2_0, h2_1⟩ := hev_in_Icc hψ i
        have hholder := abs_negMulLog_sub_le_two_sqrt h1_0 h1_1 h2_0 h2_1
        have hweyl := (abs_eigenvalues_sub_le_opNorm hM₁ hM₂ i).trans hop_le
        exact hholder.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hweyl) (by norm_num))
    _ = 2 * (q ^ A.card : ℝ) * Real.sqrt (2 * ‖Ω - ψ‖) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
        ring

theorem vonNeumannEntropy_le_of_approximate_cutAGSP {L q : ℕ}
    {Ω φ : State L q} {A : Finset (Vertex L)} {K : Operator L q}
    {D : ℕ} {δ : ℝ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D δ) (hδ : 0 ≤ δ)
    (hφ : HasStateSchmidtRankLe A φ 1) (hc : inner ℂ Ω φ ≠ 0)
    (hsmall : δ * ‖φ‖ / ‖inner ℂ Ω φ‖ < 1) :
    vonNeumannEntropy Ω A ≤
      Real.log D + 2 * (q ^ A.card : ℝ) * Real.sqrt (4 * (δ * ‖φ‖ / ‖inner ℂ Ω φ‖)) := by
  obtain ⟨hnorm_hat, _, hent_hat, hhat_err⟩ :=
    agsp_normalized_state_approx hΩ hagsp hδ hφ hc hsmall
  let ψ_hat : State L q :=
    ((‖(inner ℂ Ω φ)⁻¹ • asMap K φ‖⁻¹ : ℝ) : ℂ) • ((inner ℂ Ω φ)⁻¹ • asMap K φ)
  have hpert := abs_vonNeumannEntropy_sub_le_of_state_distance hΩ hnorm_hat A
  have hsymm : ‖Ω - ψ_hat‖ = ‖ψ_hat - Ω‖ := norm_sub_rev Ω ψ_hat
  have h2err : 2 * ‖Ω - ψ_hat‖ ≤ 4 * (δ * ‖φ‖ / ‖inner ℂ Ω φ‖) := by
    rw [hsymm]
    linarith [hhat_err]
  have hdiff : vonNeumannEntropy Ω A - vonNeumannEntropy ψ_hat A ≤
      2 * (q ^ A.card : ℝ) * Real.sqrt (4 * (δ * ‖φ‖ / ‖inner ℂ Ω φ‖)) := by
    calc
      vonNeumannEntropy Ω A - vonNeumannEntropy ψ_hat A
        ≤ |vonNeumannEntropy Ω A - vonNeumannEntropy ψ_hat A| := le_abs_self _
      _ ≤ 2 * (q ^ A.card : ℝ) * Real.sqrt (2 * ‖Ω - ψ_hat‖) := hpert
      _ ≤ 2 * (q ^ A.card : ℝ) * Real.sqrt (4 * (δ * ‖φ‖ / ‖inner ℂ Ω φ‖)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2err) (by positivity)
  linarith [hent_hat, hdiff]

theorem vonNeumannEntropy_le_of_approximate_cutAGSP_autoSeed {L q : ℕ}
    {Ω : State L q} {A : Finset (Vertex L)} {K : Operator L q}
    {D : ℕ} {δ : ℝ}
    (hΩ : ‖Ω‖ = 1) (hagsp : IsCutOperatorAGSP Ω A K D δ) (hδ : 0 ≤ δ)
    (hsmall : δ * Real.sqrt (q ^ (L ^ 2)) < 1) :
    vonNeumannEntropy Ω A ≤
      Real.log D + 2 * (q ^ A.card : ℝ) * Real.sqrt (4 * (δ * Real.sqrt (q ^ (L ^ 2)))) := by
  obtain ⟨c, hnorm_c, hrank_c, hov_ge, hc_ne⟩ := exists_computational_ket_overlap_ge hΩ A
  have hq_pos : 0 < (q ^ (L ^ 2) : ℝ) := by
    by_contra hle
    have h0 : (q ^ (L ^ 2) : ℝ) = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hcard : Fintype.card (Configuration L q) = 0 := by
      have hc1 : Fintype.card (Configuration L q) = q ^ (L ^ 2) := by
        change Fintype.card (Vertex L → Fin q) = q ^ (L ^ 2)
        rw [Fintype.card_fun, card_vertex, Fintype.card_fin]
      have hc0 : q ^ (L ^ 2) = 0 := by exact_mod_cast h0
      omega
    have hempty : IsEmpty (Configuration L q) := Fintype.card_eq_zero_iff.mp hcard
    exact hempty.false c
  have hsqrt_inv : Real.sqrt ((q ^ (L ^ 2) : ℝ)⁻¹) = (Real.sqrt (q ^ (L ^ 2)))⁻¹ :=
    Real.sqrt_inv _
  rw [hsqrt_inv] at hov_ge
  have hsqrt_pos : 0 < Real.sqrt (q ^ (L ^ 2)) := Real.sqrt_pos.mpr hq_pos
  have hinv_pos : 0 < (Real.sqrt (q ^ (L ^ 2)))⁻¹ := inv_pos.mpr hsqrt_pos
  have hdiv_le : δ * ‖productGround c‖ / ‖inner ℂ Ω (productGround c)‖ ≤
      δ * Real.sqrt (q ^ (L ^ 2)) := by
    rw [hnorm_c, mul_one]
    calc
      δ / ‖inner ℂ Ω (productGround c)‖
        ≤ δ / (Real.sqrt (q ^ (L ^ 2)))⁻¹ :=
          div_le_div_of_nonneg_left hδ hinv_pos hov_ge
      _ = δ * Real.sqrt (q ^ (L ^ 2)) := div_inv_eq_mul _ _
  have hsmall_c : δ * ‖productGround c‖ / ‖inner ℂ Ω (productGround c)‖ < 1 :=
    lt_of_le_of_lt hdiv_le hsmall
  have hent := vonNeumannEntropy_le_of_approximate_cutAGSP hΩ hagsp hδ hrank_c hc_ne hsmall_c
  refine hent.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiv_le (by norm_num))) (by positivity)

def negZeroProjectorOnsite (v : Vertex 2) : Operator 2 2 :=
  Matrix.diagonal (fun x => if x v = 0 then (-1 : ℂ) else 0)

def zeroRegionProjector (S : Finset (Vertex 2)) :
    Matrix (RegionConfiguration 2 S) (RegionConfiguration 2 S) ℂ :=
  fun x y => if x = (fun _ => 0) ∧ y = (fun _ => 0) then 1 else 0

def zeroCutProjector (A : Finset (Vertex 2)) : Operator 2 2 :=
  ∑ _i : Fin 1, liftCutProduct A (zeroRegionProjector A) (zeroRegionProjector Aᶜ)

private theorem negZeroHamiltonian_eq_sub_four :
    Hamiltonian negZeroProjectorOnsite (fun _ : Edge 2 => (0 : Operator 2 2)) =
      productHamiltonian (fun _ : Vertex 2 => (0 : Fin 2)) - (4 : ℂ) • 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    have hcard : (Finset.univ : Finset (Vertex 2)).card = 4 := by decide
    simp only [Hamiltonian, negZeroProjectorOnsite, productHamiltonian, productOnsite,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, Finset.sum_const_zero, add_zero,
      Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
    have hsum : (∑ v : Vertex 2, (if x v = 0 then (-1 : ℂ) else 0)) =
        (∑ v : Vertex 2, (if x v = 0 then (0 : ℂ) else 1)) - 4 := by
      have hpoint : ∀ v : Vertex 2,
          (if x v = 0 then (-1 : ℂ) else 0) = (if x v = 0 then (0 : ℂ) else 1) - 1 := by
        intro v
        split_ifs <;> norm_num
      simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, hcard]
      norm_num
    exact hsum
  · simp [Hamiltonian, negZeroProjectorOnsite, productHamiltonian, productOnsite,
      Matrix.sum_apply, hxy]

private theorem asMap_zeroCutProjector_apply (A : Finset (Vertex 2)) (ψ : State 2 2) :
    asMap (zeroCutProjector A) ψ = (inner ℂ allZeroState ψ) • allZeroState := by
  classical
  have hK : zeroCutProjector A =
      fun x y => if x = (fun _ => 0) ∧ y = (fun _ => 0) then (1 : ℂ) else 0 := by
    apply splitOperator_injective A
    ext ⟨x, z⟩ ⟨y, w⟩
    simp only [zeroCutProjector, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      splitOperator_liftCutProduct, Matrix.kroneckerMap_apply, zeroRegionProjector]
    have h00 : configurationEquiv (q := 2) A ((fun _ => 0), (fun _ => 0)) = (fun _ => 0) := by
      funext v
      simp [configurationEquiv, joinConfigurations]
    have hxz : joinConfigurations A x z = (fun _ => 0) ↔
        x = (fun _ => 0) ∧ z = (fun _ => 0) := by
      change configurationEquiv (q := 2) A (x, z) = _ ↔ _
      rw [← h00, (configurationEquiv (q := 2) A).injective.eq_iff, Prod.mk.injEq]
    have hyw : joinConfigurations A y w = (fun _ => 0) ↔
        y = (fun _ => 0) ∧ w = (fun _ => 0) := by
      change configurationEquiv (q := 2) A (y, w) = _ ↔ _
      rw [← h00, (configurationEquiv (q := 2) A).injective.eq_iff, Prod.mk.injEq]
    change _ = (if joinConfigurations A x z = (fun _ => 0) ∧
      joinConfigurations A y w = (fun _ => 0) then (1 : ℂ) else 0)
    simp only [hxz, hyw]
    by_cases hx : x = (fun _ => 0) <;> by_cases hy : y = (fun _ => 0) <;>
      by_cases hz : z = (fun _ => 0) <;> by_cases hw : w = (fun _ => 0) <;>
      simp [hx, hy, hz, hw]
  have hin : inner ℂ allZeroState ψ = ψ (fun _ => 0) := by
    simp [allZeroState, EuclideanSpace.inner_single_left]
  ext x
  rw [asMap_apply, hK, hin]
  by_cases hx : x = (fun _ => 0)
  · subst hx
    simp [allZeroState]
  · simp [allZeroState, hx]

theorem product_hamiltonian_agsp_control (A : Finset (Vertex 2)) (C : ℝ) (hC : 0 ≤ C) :
    IsGridHamiltonian 1 negZeroProjectorOnsite (fun _ => 0) ∧
    UniqueGround (Hamiltonian negZeroProjectorOnsite (fun _ => 0)) allZeroState (-4) ∧
    FullSystemGap (Hamiltonian negZeroProjectorOnsite (fun _ => 0)) allZeroState (-4) 1 ∧
    IsCutOperatorAGSP allZeroState A (zeroCutProjector A) 1 0 ∧
    vonNeumannEntropy allZeroState A = 0 ∧
    vonNeumannEntropy allZeroState A ≤ C * boundary A := by
  classical
  let c₀ : Configuration 2 2 := fun _ => 0
  have hall : allZeroState = productGround c₀ := rfl
  have hisGrid : IsGridHamiltonian 1 negZeroProjectorOnsite (fun _ => 0) := by
    refine ⟨fun v => ⟨?_, ?_⟩, ?_, ?_⟩
    · refine ⟨Matrix.diagonal (fun x =>
        if x ⟨v, Finset.mem_singleton_self v⟩ = 0 then (-1 : ℂ) else 0), ?_⟩
      rw [liftLocal_diagonal]
      rfl
    · rw [opNorm, asMap, Matrix.l2_opNorm_toEuclideanCLM, negZeroProjectorOnsite,
        Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro x
      split_ifs <;> norm_num
    · exact (productHamiltonian_isGrid c₀).2.1
    · rw [negZeroHamiltonian_eq_sub_four]
      exact (productHamiltonian_isGrid c₀).2.2.sub
        (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hasMap_sub (ψ : State 2 2) :
      asMap (Hamiltonian negZeroProjectorOnsite (fun _ => 0)) ψ =
        asMap (productHamiltonian c₀) ψ - (4 : ℂ) • ψ := by
    rw [negZeroHamiltonian_eq_sub_four]
    apply WithLp.ofLp_injective
    change (productHamiltonian c₀ - (4 : ℂ) • 1) *ᵥ ψ.ofLp =
      productHamiltonian c₀ *ᵥ ψ.ofLp - (4 : ℂ) • ψ.ofLp
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hexp_sub (ψ : State 2 2) :
      (inner ℂ ψ (asMap (Hamiltonian negZeroProjectorOnsite (fun _ => 0)) ψ)).re =
        (inner ℂ ψ (asMap (productHamiltonian c₀) ψ)).re - 4 * ‖ψ‖ ^ 2 := by
    rw [hasMap_sub, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (inner ℂ ψ (asMap (productHamiltonian c₀) ψ)).re -
      ((4 : ℂ) * (‖ψ‖ : ℂ) ^ 2).re = _
    norm_cast
  have hpg := productHamiltonian_uniqueGround c₀
  have hug : UniqueGround (Hamiltonian negZeroProjectorOnsite (fun _ => 0))
      allZeroState (-4) := by
    rw [hall]
    refine ⟨hpg.1, ?_, ?_, ?_⟩
    · rw [hasMap_sub, productHamiltonian_ground, zero_sub]
      ext x
      simp
    · intro ψ
      have hl := hpg.2.2.1 ψ
      linarith [hexp_sub ψ]
    · intro ψ hnorm heig
      apply hpg.2.2.2 ψ hnorm
      rw [hasMap_sub] at heig
      have h0 : asMap (productHamiltonian c₀) ψ = 0 := by
        rw [sub_eq_iff_eq_add.mp heig, ← add_smul]
        norm_num
      simpa using h0
  have hgap : FullSystemGap (Hamiltonian negZeroProjectorOnsite (fun _ => 0))
      allZeroState (-4) 1 := by
    rw [hall]
    intro ψ
    have hg0 := productHamiltonian_gap c₀ ψ
    linarith [hexp_sub ψ]
  have hagsp : IsCutOperatorAGSP allZeroState A (zeroCutProjector A) 1 0 := by
    refine ⟨⟨fun _ => zeroRegionProjector A, fun _ => zeroRegionProjector Aᶜ, rfl⟩, ?_, ?_⟩
    · rw [asMap_zeroCutProjector_apply, inner_self_eq_norm_sq_to_K, allZeroState_norm]
      simp
    · intro ψ horth
      rw [asMap_zeroCutProjector_apply, horth, zero_smul, norm_zero, zero_mul]
  have hent0 : vonNeumannEntropy allZeroState A = 0 := by
    rw [hall, vonNeumannEntropy_productGround]
  exact ⟨hisGrid, hug, hgap, hagsp, hent0,
    hent0.trans_le (mul_nonneg hC (boundary_nonneg A))⟩

def originHorizEdge : Edge 2 :=
  ⟨((0, 0), (0, 1)), Or.inr ⟨rfl, rfl⟩⟩

def originBellDimer : State 2 2 :=
  edgeBellState originHorizEdge

theorem bell_dimer_cutRank_control :
    let A : Finset (Vertex 2) := {(0, 0)}
    ‖originBellDimer‖ = 1 ∧
    HasStateSchmidtRankLe A originBellDimer 2 ∧
    ¬ HasStateSchmidtRankLe A originBellDimer 1 ∧
    vonNeumannEntropy originBellDimer A = Real.log 2 ∧
    0 < vonNeumannEntropy originBellDimer A ∧
    vonNeumannEntropy originBellDimer A ≤ Real.log (2 : ℕ) := by
  dsimp only
  let A : Finset (Vertex 2) := {(0, 0)}
  have hnorm : ‖originBellDimer‖ = 1 := edgeBellState_norm originHorizEdge
  have hent : vonNeumannEntropy originBellDimer A = Real.log 2 :=
    edgeBellState_entropy_left originHorizEdge
  have hpos : 0 < vonNeumannEntropy originBellDimer A := by
    rw [hent]
    exact Real.log_pos (by norm_num)
  have hrank2 : HasStateSchmidtRankLe A originBellDimer 2 := by
    let v00 : {v : Vertex 2 // v ∈ A} := ⟨(0, 0), Finset.mem_singleton_self _⟩
    let U : Matrix (RegionConfiguration 2 A) (Fin 2) ℂ :=
      fun x i => if x v00 = i then 1 else 0
    let V : Matrix (Fin 2) (RegionConfiguration 2 Aᶜ) ℂ :=
      fun i z => coefficientMatrix originBellDimer A (fun _ => i) z
    refine ⟨U, V, ?_⟩
    ext x z
    rw [Matrix.mul_apply]
    dsimp only [U, V]
    rw [Finset.sum_eq_single (x v00)]
    · simp only [↓reduceIte, one_mul]
      have hx : (fun _ : {v : Vertex 2 // v ∈ A} => x v00) = x := by
        funext ⟨w, hw⟩
        have hw' : w = (0, 0) := Finset.mem_singleton.mp hw
        subst hw'
        rfl
      rw [hx]
    · intro b _ hb
      simp [hb.symm]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  have hnot1 : ¬ HasStateSchmidtRankLe A originBellDimer 1 := by
    intro hr1
    have hle := vonNeumannEntropy_le_log_cutRank originBellDimer hnorm A 1 hr1
    simp only [Nat.cast_one, Real.log_one] at hle
    linarith
  exact ⟨hnorm, hrank2, hnot1, hent, hpos,
    vonNeumannEntropy_le_log_cutRank originBellDimer hnorm A 2 hrank2⟩

theorem isCutOperatorAGSP_one_trivial {L q : ℕ} (Ω : State L q) (A : Finset (Vertex L)) :
    IsCutOperatorAGSP Ω A (1 : Operator L q) 1 1 := by
  have h1 : (1 : Operator L q) = ∑ _i : Fin 1, liftCutProduct A 1 1 := by
    rw [Finset.univ_unique, Finset.sum_singleton, liftCutProduct,
      liftLocal_one, liftLocal_one, mul_one]
  have hasMap1 : ∀ φ : State L q, asMap (1 : Operator L q) φ = φ := by
    intro φ
    apply WithLp.ofLp_injective
    change (1 : Operator L q) *ᵥ φ.ofLp = φ.ofLp
    exact Matrix.one_mulVec φ.ofLp
  refine ⟨⟨fun _ => 1, fun _ => 1, h1⟩, hasMap1 Ω, ?_⟩
  intro ψ _
  rw [hasMap1 ψ, one_mul]

theorem not_isCutOperatorAGSP_identity_of_delta_lt_one {L q : ℕ}
    (hL : 1 ≤ L) (hq : 2 ≤ q) (Ω : State L q) (A : Finset (Vertex L))
    (D : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ¬ IsCutOperatorAGSP Ω A (1 : Operator L q) D δ := by
  intro hagsp
  obtain ⟨ψ, hne, horth⟩ := exists_nonzero_orthogonal_grid hL hq Ω
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
  have hasMap1 : asMap (1 : Operator L q) ψ = ψ := by
    apply WithLp.ofLp_injective
    change (1 : Operator L q) *ᵥ ψ.ofLp = ψ.ofLp
    exact Matrix.one_mulVec ψ.ofLp
  have hle := hagsp.2.2 ψ horth
  rw [hasMap1] at hle
  nlinarith [hle, hpos, hδ]

def rowZeroCut : Finset (Vertex 2) := {(0, 0), (0, 1)}

def rowSwapConfig (x : Configuration 2 2) : Configuration 2 2 :=
  fun v => x (if v.1 = 0 then (1, v.2) else (0, v.2))

def rowSwapOperator : Operator 2 2 :=
  fun x y => if x = rowSwapConfig y then 1 else 0

private def rowZeroToComplEquiv :
    RegionConfiguration 2 rowZeroCut ≃ RegionConfiguration 2 rowZeroCutᶜ where
  toFun xA := fun ⟨v, _⟩ =>
    xA ⟨(0, v.2), by
      rcases v with ⟨_, j⟩
      fin_cases j <;> simp [rowZeroCut]⟩
  invFun xAc := fun ⟨v, _⟩ =>
    xAc ⟨(1, v.2), by
      rcases v with ⟨_, j⟩
      fin_cases j <;> simp [rowZeroCut]⟩
  left_inv xA := by
    funext ⟨⟨i, j⟩, hv⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · simp [rowZeroCut] at hv
    · simp [rowZeroCut] at hv
  right_inv xAc := by
    funext ⟨⟨i, j⟩, hv⟩
    fin_cases i <;> fin_cases j
    · simp [rowZeroCut] at hv
    · simp [rowZeroCut] at hv
    · rfl
    · rfl

theorem reshuffleCutMatrix_rowSwapOperator_rank :
    (reshuffleCutMatrix rowZeroCut rowSwapOperator).rank = 16 := by
  let P := RegionConfiguration 2 rowZeroCut × RegionConfiguration 2 rowZeroCut
  let R := RegionConfiguration 2 rowZeroCutᶜ × RegionConfiguration 2 rowZeroCutᶜ
  let M : Matrix P R ℂ := reshuffleCutMatrix rowZeroCut rowSwapOperator
  let eSwap : P ≃ R :=
    (Equiv.prodComm _ _).trans (rowZeroToComplEquiv.prodCongr rowZeroToComplEquiv)
  have hM_entry : ∀ (p : P) (r : R), M p r = if r = eSwap p then 1 else 0 := by
    intro ⟨xA, yA⟩ ⟨xAc, yAc⟩
    change (if joinConfigurations rowZeroCut xA xAc =
        rowSwapConfig (joinConfigurations rowZeroCut yA yAc) then (1 : ℂ) else 0) =
      if (xAc, yAc) = (rowZeroToComplEquiv yA, rowZeroToComplEquiv xA) then 1 else 0
    have hiff : joinConfigurations rowZeroCut xA xAc =
        rowSwapConfig (joinConfigurations rowZeroCut yA yAc) ↔
        (xAc, yAc) = (rowZeroToComplEquiv yA, rowZeroToComplEquiv xA) := by
      constructor
      · intro h
        apply Prod.ext
        · funext ⟨⟨i, j⟩, hv⟩
          have hv1 := congrFun h (1, j)
          fin_cases i
          · fin_cases j <;> simp [rowZeroCut] at hv
          · have hnot0 : ((1 : Fin 2), j) ∉ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
            have hin0 : ((0 : Fin 2), j) ∈ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
            simpa [joinConfigurations, rowSwapConfig, rowZeroToComplEquiv, hnot0, hin0] using hv1
        · funext ⟨⟨i, j⟩, hv⟩
          have hv0 := congrFun h (0, j)
          fin_cases i
          · fin_cases j <;> simp [rowZeroCut] at hv
          · have hnot0 : ((1 : Fin 2), j) ∉ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
            have hin0 : ((0 : Fin 2), j) ∈ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
            simpa [joinConfigurations, rowSwapConfig, rowZeroToComplEquiv, hnot0, hin0] using hv0.symm
      · intro hpair
        have hxAc := congrArg Prod.fst hpair
        have hyAc := congrArg Prod.snd hpair
        funext ⟨i, j⟩
        fin_cases i
        · have hin0 : ((0 : Fin 2), j) ∈ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
          have hnot1 : ((1 : Fin 2), j) ∉ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
          have hy := congrFun hyAc ⟨(1, j), Finset.mem_compl.mpr hnot1⟩
          simpa [joinConfigurations, rowSwapConfig, rowZeroToComplEquiv, hin0, hnot1] using hy.symm
        · have hin0 : ((0 : Fin 2), j) ∈ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
          have hnot1 : ((1 : Fin 2), j) ∉ rowZeroCut := by fin_cases j <;> simp [rowZeroCut]
          have hx := congrFun hxAc ⟨(1, j), Finset.mem_compl.mpr hnot1⟩
          simpa [joinConfigurations, rowSwapConfig, rowZeroToComplEquiv, hin0, hnot1] using hx
    simp [hiff]
  have hMMt : M * M.transpose = 1 := by
    ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hM_entry]
    rw [Finset.sum_eq_single (eSwap p₁)]
    · simp only [↓reduceIte, one_mul, eSwap.injective.eq_iff]
    · intro r _ hr
      simp [hr]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  have hcardP : Fintype.card P = 16 := by
    have hcA : Fintype.card (RegionConfiguration 2 rowZeroCut) = 4 := by
      change Fintype.card ({v // v ∈ rowZeroCut} → Fin 2) = 4
      have hcard_cut : rowZeroCut.card = 2 := by decide
      simp [hcard_cut]
    simp [P, hcA]
  have hle_high : M.rank ≤ 16 := by
    calc
      M.rank ≤ Fintype.card P := Matrix.rank_le_card_height M
      _ = 16 := hcardP
  have hge_low : 16 ≤ M.rank := by
    have h1 : (1 : Matrix P P ℂ).rank ≤ M.rank := by
      rw [← hMMt]
      exact Matrix.rank_mul_le_left M M.transpose
    simpa [Matrix.rank_one, hcardP] using h1
  exact le_antisymm hle_high hge_low

theorem not_hasCutSchmidtRankLe_rowSwapOperator {D : ℕ} (hD : D < 16) :
    ¬ HasCutSchmidtRankLe rowZeroCut rowSwapOperator D := by
  intro hK
  have hle := reshuffleCutMatrix_rank_le_of_hasCutSchmidtRankLe hK
  linarith [hD, hle, reshuffleCutMatrix_rowSwapOperator_rank]

theorem rowSwapOperator_fixes_allZeroState :
    asMap rowSwapOperator allZeroState = allZeroState := by
  ext x
  rw [asMap_apply]
  rw [Finset.sum_eq_single (fun _ => 0)]
  · have hswap00 : rowSwapConfig (fun _ : Vertex 2 => (0 : Fin 2)) = (fun _ => 0) := rfl
    by_cases hx : x = (fun _ => 0)
    · subst hx
      simp [rowSwapOperator, allZeroState, hswap00]
    · simp [rowSwapOperator, allZeroState, hswap00, hx]
  · intro y _ hy
    simp [allZeroState, hy]
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

theorem not_isCutOperatorAGSP_rowSwapOperator (Ω : State 2 2) {D : ℕ} (hD : D < 16) (δ : ℝ) :
    ¬ IsCutOperatorAGSP Ω rowZeroCut rowSwapOperator D δ :=
  fun hagsp => not_hasCutSchmidtRankLe_rowSwapOperator hD hagsp.1

theorem zero_hamiltonian_not_gapped {L q : ℕ} (hL : 1 ≤ L) (hq : 2 ≤ q)
    (Ω : State L q) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ FullSystemGap (Hamiltonian (fun _ : Vertex L => (0 : Operator L q))
        (fun _ : Edge L => (0 : Operator L q))) Ω 0 Δ := by
  intro hgap
  obtain ⟨ψ, hne, horth⟩ := exists_nonzero_orthogonal_grid hL hq Ω
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hg := hgap ψ
  have hH0 : Hamiltonian (fun _ : Vertex L => (0 : Operator L q))
      (fun _ : Edge L => (0 : Operator L q)) = 0 := by simp [Hamiltonian]
  have hz : ‖inner ℂ Ω ψ‖ ^ 2 = 0 := by simp [horth]
  rw [hH0, hz] at hg
  simp only [asMap, map_zero, zero_apply, inner_zero_right,
    Complex.zero_re] at hg
  nlinarith [hΔ, hpos, hg]

theorem zero_hamiltonian_filter_no_contraction {L q : ℕ} (c : ℝ) (hc : c ≠ 0)
    (ψ : State L q) :
    affineFilterStepCLM (Hamiltonian (fun _ : Vertex L => (0 : Operator L q))
      (fun _ : Edge L => (0 : Operator L q))) c 0 ψ = ψ := by
  have hH0 : Hamiltonian (fun _ : Vertex L => (0 : Operator L q))
      (fun _ : Edge L => (0 : Operator L q)) = 0 := by simp [Hamiltonian]
  rw [hH0]
  simp only [affineFilterStepCLM, sub_zero, asMap, map_zero,
    smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  have h1 : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    norm_cast
    exact inv_mul_cancel₀ hc
  rw [h1, one_smul]

example : Fintype.card (Edge 2) ≤ 8 := by
  simpa using card_edge_le 2

example : ¬ (‖spectralStepCLM (productHamiltonian (zeroGridConfig 2 (by norm_num : 2 ≤ 2))) 0 4
    (productGround (singleFlipConfig (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2)))‖ ≤
    richardsonRatio 0 1 4 *
      ‖productGround (singleFlipConfig (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2))‖) :=
  (spectralStepCLM_not_richardsonRatio (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) < 4)).2.2.2.2.2

example : ¬ IsCutOperatorAGSP allZeroState rowZeroCut (1 : Operator 2 2) 16 (1 / 2) :=
  not_isCutOperatorAGSP_identity_of_delta_lt_one (by norm_num) (by norm_num)
    allZeroState rowZeroCut 16 (by norm_num)

example : ¬ IsCutOperatorAGSP allZeroState rowZeroCut rowSwapOperator 15 1 :=
  not_isCutOperatorAGSP_rowSwapOperator allZeroState (by norm_num) 1

example : vonNeumannEntropy originBellDimer ({(0, 0)} : Finset (Vertex 2)) = Real.log 2 :=
  bell_dimer_cutRank_control.2.2.2.1

assert_pure_kernel card_vertex
assert_pure_kernel edgeDirSource
assert_pure_kernel edgeDirSource_injective
assert_pure_kernel card_edge_le
assert_pure_kernel opNorm_hamiltonian_le_card
assert_pure_kernel opNorm_hamiltonian_le
assert_pure_kernel abs_expectation_le_opNorm_mul_sq
assert_pure_kernel abs_expectation_hamiltonian_le
assert_pure_kernel groundEnergy_le_opNorm
assert_pure_kernel ground_add_gap_le_of_exists_orthogonal
assert_pure_kernel exists_nonzero_orthogonal_grid
assert_pure_kernel affineFilterStepCLM
assert_pure_kernel spectralStepCLM
assert_pure_kernel richardsonCenter
assert_pure_kernel richardsonFilterCLM
assert_pure_kernel richardsonRatio
assert_pure_kernel richardsonRatio_bounds
assert_pure_kernel asMap_isSymmetric
assert_pure_kernel affineFilterStepCLM_isSymmetric
assert_pure_kernel affineFilterStepCLM_fixed_point
assert_pure_kernel spectralStepCLM_pow_ground
assert_pure_kernel richardsonFilterCLM_pow_ground
assert_pure_kernel affineFilterStepCLM_orthogonal_invariant
assert_pure_kernel spectralStepCLM_orthogonal_invariant
assert_pure_kernel richardsonFilterCLM_pow_orthogonal_invariant
assert_pure_kernel orthogonal_rayleigh_interval
assert_pure_kernel symmetric_norm_le_of_quad_on_orthogonal
assert_pure_kernel richardsonFilterCLM_norm_le_orthogonal
assert_pure_kernel richardsonFilterCLM_pow_norm_le_orthogonal
assert_pure_kernel richardsonFilterCLM_ground_projection_error
assert_pure_kernel grid_richardson_projection_error
assert_pure_kernel zeroGridConfig
assert_pure_kernel singleFlipConfig
assert_pure_kernel spectralStepCLM_not_richardsonRatio
assert_pure_kernel liftCutProduct
assert_pure_kernel splitOperator_liftCutProduct
assert_pure_kernel HasCutSchmidtRankLe
assert_pure_kernel reshuffleCutMatrix
assert_pure_kernel reshuffleCutMatrix_rank_le_of_hasCutSchmidtRankLe
assert_pure_kernel HasStateSchmidtRankLe
assert_pure_kernel hasStateSchmidtRankLe_iff_sum_vecMulVec
assert_pure_kernel IsCutOperatorAGSP
assert_pure_kernel isCutOperatorAGSP_of_richardson
assert_pure_kernel asMap_mul_apply
assert_pure_kernel coefficientMatrix_liftCutProduct
assert_pure_kernel hasStateSchmidtRankLe_smul
assert_pure_kernel hasStateSchmidtRankLe_asMap
assert_pure_kernel hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one
assert_pure_kernel hasStateSchmidtRankLe_one_regionProductState
assert_pure_kernel hasStateSchmidtRankLe_one_productGround
assert_pure_kernel hasStateSchmidtRankLe_of_cutSchmidtRank_product
assert_pure_kernel one_le_of_norm_eq_one_of_hasStateSchmidtRankLe
assert_pure_kernel vonNeumannEntropy_le_log_matrixRank
assert_pure_kernel vonNeumannEntropy_le_log_cutRank
assert_pure_kernel exists_computational_ket_overlap_ge
assert_pure_kernel asMap_eq_inner_smul_of_zero_error_cutAGSP
assert_pure_kernel hasStateSchmidtRankLe_of_zero_error_cutAGSP
assert_pure_kernel log_le_boundary_of_pow_le
assert_pure_kernel vonNeumannEntropy_le_boundary_of_zero_error_cutAGSP
assert_pure_kernel vonNeumannEntropy_le_boundary_of_cutSchmidtRank_le
assert_pure_kernel agsp_seed_state_approx
assert_pure_kernel agsp_normalized_state_approx
assert_pure_kernel two_mul_negMulLog_le_one
assert_pure_kernel abs_negMulLog_sq_sub_le
assert_pure_kernel abs_negMulLog_sub_le_two_sqrt
assert_pure_kernel quad_eq_sum_eigenvalues₀
assert_pure_kernel eigenvalues₀_sub_le_opNorm
assert_pure_kernel abs_eigenvalues_sub_le_opNorm
assert_pure_kernel opNorm_matrix_le_frobenius
assert_pure_kernel frobenius_mul_sq_le
assert_pure_kernel sum_sq_coefficientMatrix
assert_pure_kernel opNorm_reducedDensity_sub_le
assert_pure_kernel abs_vonNeumannEntropy_sub_le_of_state_distance
assert_pure_kernel vonNeumannEntropy_le_of_approximate_cutAGSP
assert_pure_kernel vonNeumannEntropy_le_of_approximate_cutAGSP_autoSeed
assert_pure_kernel negZeroProjectorOnsite
assert_pure_kernel zeroRegionProjector
assert_pure_kernel zeroCutProjector
assert_pure_kernel negZeroHamiltonian_eq_sub_four
assert_pure_kernel asMap_zeroCutProjector_apply
assert_pure_kernel product_hamiltonian_agsp_control
assert_pure_kernel originHorizEdge
assert_pure_kernel originBellDimer
assert_pure_kernel bell_dimer_cutRank_control
assert_pure_kernel isCutOperatorAGSP_one_trivial
assert_pure_kernel not_isCutOperatorAGSP_identity_of_delta_lt_one
assert_pure_kernel rowZeroCut
assert_pure_kernel rowSwapConfig
assert_pure_kernel rowSwapOperator
assert_pure_kernel rowZeroToComplEquiv
assert_pure_kernel reshuffleCutMatrix_rowSwapOperator_rank
assert_pure_kernel not_hasCutSchmidtRankLe_rowSwapOperator
assert_pure_kernel rowSwapOperator_fixes_allZeroState
assert_pure_kernel not_isCutOperatorAGSP_rowSwapOperator
assert_pure_kernel zero_hamiltonian_not_gapped
assert_pure_kernel zero_hamiltonian_filter_no_contraction

assert_no_sorry card_vertex
assert_no_sorry edgeDirSource_injective
assert_no_sorry card_edge_le
assert_no_sorry opNorm_hamiltonian_le_card
assert_no_sorry opNorm_hamiltonian_le
assert_no_sorry abs_expectation_le_opNorm_mul_sq
assert_no_sorry abs_expectation_hamiltonian_le
assert_no_sorry groundEnergy_le_opNorm
assert_no_sorry ground_add_gap_le_of_exists_orthogonal
assert_no_sorry exists_nonzero_orthogonal_grid
assert_no_sorry richardsonRatio_bounds
assert_no_sorry affineFilterStepCLM_fixed_point
assert_no_sorry spectralStepCLM_pow_ground
assert_no_sorry richardsonFilterCLM_pow_ground
assert_no_sorry affineFilterStepCLM_orthogonal_invariant
assert_no_sorry spectralStepCLM_orthogonal_invariant
assert_no_sorry richardsonFilterCLM_pow_orthogonal_invariant
assert_no_sorry orthogonal_rayleigh_interval
assert_no_sorry richardsonFilterCLM_norm_le_orthogonal
assert_no_sorry richardsonFilterCLM_pow_norm_le_orthogonal
assert_no_sorry richardsonFilterCLM_ground_projection_error
assert_no_sorry grid_richardson_projection_error
assert_no_sorry spectralStepCLM_not_richardsonRatio
assert_no_sorry splitOperator_liftCutProduct
assert_no_sorry reshuffleCutMatrix_rank_le_of_hasCutSchmidtRankLe
assert_no_sorry hasStateSchmidtRankLe_iff_sum_vecMulVec
assert_no_sorry isCutOperatorAGSP_of_richardson
assert_no_sorry asMap_mul_apply
assert_no_sorry coefficientMatrix_liftCutProduct
assert_no_sorry hasStateSchmidtRankLe_smul
assert_no_sorry hasStateSchmidtRankLe_asMap
assert_no_sorry hasStateSchmidtRankLe_of_cutSchmidtRank_of_rank_one
assert_no_sorry hasStateSchmidtRankLe_one_regionProductState
assert_no_sorry hasStateSchmidtRankLe_one_productGround
assert_no_sorry hasStateSchmidtRankLe_of_cutSchmidtRank_product
assert_no_sorry one_le_of_norm_eq_one_of_hasStateSchmidtRankLe
assert_no_sorry vonNeumannEntropy_le_log_matrixRank
assert_no_sorry vonNeumannEntropy_le_log_cutRank
assert_no_sorry exists_computational_ket_overlap_ge
assert_no_sorry asMap_eq_inner_smul_of_zero_error_cutAGSP
assert_no_sorry hasStateSchmidtRankLe_of_zero_error_cutAGSP
assert_no_sorry vonNeumannEntropy_le_boundary_of_zero_error_cutAGSP
assert_no_sorry vonNeumannEntropy_le_boundary_of_cutSchmidtRank_le
assert_no_sorry agsp_seed_state_approx
assert_no_sorry agsp_normalized_state_approx
assert_no_sorry abs_negMulLog_sub_le_two_sqrt
assert_no_sorry abs_eigenvalues_sub_le_opNorm
assert_no_sorry opNorm_reducedDensity_sub_le
assert_no_sorry abs_vonNeumannEntropy_sub_le_of_state_distance
assert_no_sorry vonNeumannEntropy_le_of_approximate_cutAGSP
assert_no_sorry vonNeumannEntropy_le_of_approximate_cutAGSP_autoSeed
assert_no_sorry product_hamiltonian_agsp_control
assert_no_sorry bell_dimer_cutRank_control
assert_no_sorry isCutOperatorAGSP_one_trivial
assert_no_sorry not_isCutOperatorAGSP_identity_of_delta_lt_one
assert_no_sorry reshuffleCutMatrix_rowSwapOperator_rank
assert_no_sorry not_hasCutSchmidtRankLe_rowSwapOperator
assert_no_sorry rowSwapOperator_fixes_allZeroState
assert_no_sorry not_isCutOperatorAGSP_rowSwapOperator
assert_no_sorry zero_hamiltonian_not_gapped
assert_no_sorry zero_hamiltonian_filter_no_contraction
assert_no_sorry asMap_isSymmetric
assert_no_sorry affineFilterStepCLM_isSymmetric
assert_no_sorry symmetric_norm_le_of_quad_on_orthogonal
assert_no_sorry log_le_boundary_of_pow_le
assert_no_sorry two_mul_negMulLog_le_one
assert_no_sorry abs_negMulLog_sq_sub_le
assert_no_sorry quad_eq_sum_eigenvalues₀
assert_no_sorry eigenvalues₀_sub_le_opNorm
assert_no_sorry opNorm_matrix_le_frobenius
assert_no_sorry frobenius_mul_sq_le
assert_no_sorry sum_sq_coefficientMatrix
assert_no_sorry negZeroHamiltonian_eq_sub_four
assert_no_sorry asMap_zeroCutProjector_apply

end PhysProof.GridAreaLaw
