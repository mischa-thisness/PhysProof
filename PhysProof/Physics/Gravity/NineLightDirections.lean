import PhysProof.Physics.Gravity.LightBeamExistence

/-! Nine Light Directions — For ∇T = 0 on a connected 4D patch, field equation ⟺ heat = T dS to order ε² on beams in nine null directions per point with independent squares; in flat space eight fixed directions are never enough. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates} {x k : Coordinates}

def symmetricOf : (Fin 10 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun v := !![v 0, v 1, v 2, v 3; v 1, v 4, v 5, v 6; v 2, v 5, v 7, v 8; v 3, v 6, v 8, v 9]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem symmetricOf_transpose (v : Fin 10 → ℝ) : (symmetricOf v)ᵀ = symmetricOf v := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem exists_symmetricOf {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Bᵀ = B) :
    ∃ v, symmetricOf v = B := by
  have h : ∀ i j, B j i = B i j := fun i j => congrFun (congrFun hB i) j
  refine ⟨![B 0 0, B 0 1, B 0 2, B 0 3, B 1 1, B 1 2, B 1 3, B 2 2, B 2 3, B 3 3], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _

theorem symmetricOf_injective : Function.Injective symmetricOf := by
  intro v w h
  have e : ∀ i j, symmetricOf v i j = symmetricOf w i j := fun i j => by rw [h]
  ext n
  fin_cases n
  exacts [e 0 0, e 0 1, e 0 2, e 0 3, e 1 1, e 1 2, e 1 3, e 2 2, e 2 3, e 3 3]

def pairing (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ a, ∑ b, B a b * M a b
  map_add' M N := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem pairing_square (B : Matrix (Fin 4) (Fin 4) ℝ) (k : Coordinates) :
    pairing B (vecMulVec k k) = quad B k k := by
  rw [quad_eq_sum]
  simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec_apply, mul_assoc]

def evalSquares {ι : Type*} (k : ι → Coordinates) : (Fin 10 → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := quad (symmetricOf v) (k i) (k i)
  map_add' v w := by
    ext i
    simp [quad, Matrix.add_mulVec]
  map_smul' c v := by
    ext i
    simp [quad, Matrix.smul_mulVec]

theorem eq_zero_of_sum_mul_self {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∑ a, ∑ b, M a b * M a b = 0) : M = 0 := by
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_self_nonneg (M a b)).mp h a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_self_nonneg (M a b)).mp h1 b (Finset.mem_univ b)
  exact mul_self_eq_zero.mp h2

theorem evalSquares_surjective {ι : Type*} [Finite ι] {k : ι → Coordinates}
    (hk : LinearIndependent ℝ fun i => vecMulVec (k i) (k i)) :
    Function.Surjective (evalSquares k) := by
  have := Fintype.ofFinite ι
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hφr⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  classical
  have hφs : ∀ y : ι → ℝ, φ y = ∑ i, y i * φ (Pi.single i 1) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  set M : Matrix (Fin 4) (Fin 4) ℝ := ∑ i, φ (Pi.single i 1) • vecMulVec (k i) (k i) with hM
  have hMs : Mᵀ = M := by
    ext a b
    simp only [hM, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (k i b)]
  have hzero : ∀ v, pairing (symmetricOf v) M = 0 := by
    intro v
    have h0 : φ (evalSquares k v) = 0 := hφr (LinearMap.mem_range_self _ v)
    rw [hφs] at h0
    rw [hM, map_sum, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, pairing_square, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨v, hv⟩ := exists_symmetricOf hMs
  have h1 : ∑ a, ∑ b, M a b * M a b = 0 := by
    have := hzero v
    rwa [hv] at this
  have hc := Fintype.linearIndependent_iff.mp hk (fun i => φ (Pi.single i 1))
    (eq_zero_of_sum_mul_self h1)
  refine hφ (LinearMap.ext fun y => ?_)
  rw [hφs]
  simp [hc]

theorem proportional_of_nine_directions {G B : Matrix (Fin 4) (Fin 4) ℝ} (hG : Gᵀ = G)
    (hG0 : G ≠ 0) (hB : Bᵀ = B) {k : Fin 9 → Coordinates}
    (hk : LinearIndependent ℝ fun i => vecMulVec (k i) (k i))
    (hnull : ∀ i, quad G (k i) (k i) = 0) (hBk : ∀ i, quad B (k i) (k i) = 0) :
    ∃ f : ℝ, B = f • G := by
  obtain ⟨u, hu⟩ := exists_symmetricOf hG
  obtain ⟨w, hw⟩ := exists_symmetricOf hB
  have hsum := LinearMap.finrank_range_add_finrank_ker (evalSquares k)
  rw [LinearMap.range_eq_top.mpr (evalSquares_surjective hk), finrank_top] at hsum
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  have h1 : Module.finrank ℝ (LinearMap.ker (evalSquares k)) = 1 := by omega
  have hmu : u ∈ LinearMap.ker (evalSquares k) := by
    rw [LinearMap.mem_ker]
    ext i
    change quad (symmetricOf u) (k i) (k i) = 0
    rw [hu, hnull]
  have hmw : w ∈ LinearMap.ker (evalSquares k) := by
    rw [LinearMap.mem_ker]
    ext i
    change quad (symmetricOf w) (k i) (k i) = 0
    rw [hw, hBk]
  have hu0 : (⟨u, hmu⟩ : LinearMap.ker (evalSquares k)) ≠ 0 := by
    intro h
    apply hG0
    rw [← hu, show u = 0 from congrArg Subtype.val h, map_zero]
  obtain ⟨f, hf⟩ := (finrank_eq_one_iff_of_ne_zero' _ hu0).mp h1 ⟨w, hmw⟩
  refine ⟨f, ?_⟩
  rw [← hw, ← hu, ← map_smul]
  exact congrArg symmetricOf (congrArg Subtype.val hf).symm

theorem exists_not_proportional (G : Matrix (Fin 4) (Fin 4) ℝ) (S : Finset Coordinates)
    (hS : S.card ≤ 8) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, Bᵀ = B ∧ (∀ k ∈ S, quad B k k = 0) ∧ ∀ f : ℝ, B ≠ f • G := by
  let L := (evalSquares fun k : S => (k : Coordinates)).prod ((pairing G).comp symmetricOf)
  have hL : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self, Fintype.card_fin]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  rw [LinearMap.mem_ker] at hv
  have h1 : evalSquares (fun k : S => (k : Coordinates)) v = 0 := congrArg Prod.fst hv
  have h2 : pairing G (symmetricOf v) = 0 := congrArg Prod.snd hv
  refine ⟨symmetricOf v, symmetricOf_transpose v, fun k hk => congrFun h1 ⟨k, hk⟩, fun f hf => ?_⟩
  have h3 : ∑ a, ∑ b, symmetricOf v a b * symmetricOf v a b = 0 := by
    have h4 : f * pairing G (symmetricOf v) = 0 := by rw [h2, mul_zero]
    rw [← h4]
    simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [hf, Matrix.smul_apply, smul_eq_mul]
  exact hv0 (symmetricOf_injective ((eq_zero_of_sum_mul_self h3).trans (map_zero _).symm))

theorem LightBeam.clausius_iff_null_equation (hg : IsMetricOn g U) (hT : Smooth U T)
    (b : LightBeam g U x k) (h : b.Horizon) {ħ κ η : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) (hη : 0 < η) :
    ((fun ε => heatFlux κ (fun l =>
          quad (T (h.path l)) (b.field (h.path l)) (b.field (h.path l))) ε -
        unruhTemperature ħ κ * (η * (h.area 0 - h.area (-ε)))) =o[𝓝[>] 0] fun ε => ε ^ 2) ↔
      quad (ricciMatrix g x) k k = 2 * Real.pi / (ħ * η) * quad (T x) k k := by
  have h1 := (b.toLocalHorizon hg hT h).generator.clausius_iff hħ hκ hη
  rw [(b.toLocalHorizon hg hT h).start, (b.toLocalHorizon hg hT h).direction] at h1
  exact h1

def ClausiusOnLightBeamsAlong (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (D : Set (Coordinates × Coordinates)) (U : Set Coordinates) (ħ η : ℝ) : Prop :=
  ∀ p ∈ D, ∃ κ > 0, ∃ (b : LightBeam g U p.1 p.2) (h : b.Horizon),
    (fun ε => heatFlux κ (fun l =>
        quad (T (h.path l)) (b.field (h.path l)) (b.field (h.path l))) ε -
      unruhTemperature ħ κ * (η * (h.area 0 - h.area (-ε)))) =o[𝓝[>] 0] fun ε => ε ^ 2

theorem clausius_on_light_beams_iff_along_all {ħ η : ℝ} :
    ClausiusOnLightBeams g T U ħ η ↔
      ClausiusOnLightBeamsAlong g T {p | p.1 ∈ U ∧ quad (g p.1) p.2 p.2 = 0} U ħ η :=
  ⟨fun h p hp => h p.1 hp.1 p.2 hp.2, fun h x hx k hk => h (x, k) ⟨hx, hk⟩⟩

theorem clausius_along_iff_null_equation (hg : IsMetricOn g U) (hT : Smooth U T)
    {D : Set (Coordinates × Coordinates)} {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnLightBeamsAlong g T D U ħ η ↔ ∀ p ∈ D, p.1 ∈ U ∧ quad (g p.1) p.2 p.2 = 0 ∧
      quad (ricciMatrix g p.1) p.2 p.2 = 2 * Real.pi / (ħ * η) * quad (T p.1) p.2 p.2 := by
  refine forall₂_congr fun p _ => ⟨?_, ?_⟩
  · rintro ⟨κ, hκ, b, h, hh⟩
    have hn := b.null p.1 b.mem
    rw [b.direction] at hn
    exact ⟨b.subset b.mem, hn, (b.clausius_iff_null_equation hg hT h hħ hκ hη).mp hh⟩
  · rintro ⟨hx, hk, hE⟩
    obtain ⟨b, -⟩ := exists_lightBeam hg hx hk
    obtain ⟨h⟩ := b.exists_horizon hg
    exact ⟨1, one_pos, b, h, (b.clausius_iff_null_equation hg hT h hħ one_pos hη).mpr hE⟩

theorem continuousAt_quad {A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hA : Smooth U A) (hx : x ∈ U) (k : Coordinates) :
    ContinuousAt (fun p : Coordinates × Coordinates => quad (A p.1) p.2 p.2) (x, k) := by
  simp only [quad_eq_sum]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have h1 : ContinuousAt (fun p : Coordinates × Coordinates => A p.1 a b) (x, k) :=
    ContinuousAt.comp (f := Prod.fst) (g := fun y => A y a b)
      ((hA a b).continuousOn.continuousAt (hU.mem_nhds hx)) continuousAt_fst
  have h2 : ∀ c, ContinuousAt (fun p : Coordinates × Coordinates => p.2 c) (x, k) := fun c =>
    ((continuous_apply c).comp continuous_snd).continuousAt
  exact (h1.mul (h2 a)).mul (h2 b)

theorem eq_zero_of_mem_closure {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X} {a : X}
    (ha : a ∈ closure s) (hf : ContinuousAt f a) (hs : ∀ y ∈ s, f y = 0) : f a = 0 := by
  have h := hf.continuousWithinAt.mem_closure_image ha
  have h2 : f '' s ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hs y hy
  simpa using closure_mono h2 h

theorem quad_eq_zero_of_mem_closure {A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hA : Smooth U A) (hx : x ∈ U) {D : Set (Coordinates × Coordinates)}
    (hk : (x, k) ∈ closure D) (hD : ∀ p ∈ D, quad (A p.1) p.2 p.2 = 0) : quad (A x) k k = 0 := by
  have h := eq_zero_of_mem_closure hk (continuousAt_quad hU hA hx k) hD
  exact h

theorem ricciMatrix_transpose (hg : IsMetricOn g U) (hx : x ∈ U) :
    (ricciMatrix g x)ᵀ = ricciMatrix g x := by
  ext b d
  exact hg.ricci_symm hx d b

def HasNineDirections (K : Set Coordinates) : Prop :=
  ∃ k : Fin 9 → Coordinates, (∀ i, k i ∈ K) ∧ LinearIndependent ℝ fun i => vecMulVec (k i) (k i)

seal ricciMatrix in
theorem clausius_on_light_beams_of_along (hg : IsMetricOn g U) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) {D : Set (Coordinates × Coordinates)}
    (hD : U ⊆ closure {x | x ∈ U ∧ HasNineDirections {k | (x, k) ∈ closure D}})
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnLightBeamsAlong g T D U ħ η) :
    ClausiusOnLightBeams g T U ħ η := by
  rw [clausius_along_iff_null_equation hg hT hħ hη] at hC
  rw [clausius_on_light_beams_iff_along_all, clausius_along_iff_null_equation hg hT hħ hη]
  set c := 2 * Real.pi / (ħ * η) with hc
  have hU := hg.isOpen
  let S : Coordinates → Matrix (Fin 4) (Fin 4) ℝ := fun y => ricciMatrix g y - c • T y
  have hS : Smooth U S := (IsMetricOn.smooth_ricciMatrix hg).sub fun a b =>
    contDiffOn_const.mul (hT a b)
  have hSq : ∀ y v, quad (S y) v v = quad (ricciMatrix g y) v v - c * quad (T y) v v := by
    intro y v
    simp [S, quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  have hSs : ∀ y ∈ U, (S y)ᵀ = S y := by
    intro y hy
    rw [Matrix.transpose_sub, Matrix.transpose_smul, ricciMatrix_transpose hg hy, hTsymm y hy]
  clear_value S
  let f : Coordinates → ℝ := fun y => (∑ d, ((g y)⁻¹ * S y) d d) / 4
  have hfs : ContDiffOn ℝ ∞ f U :=
    (ContDiffOn.sum fun d _ => (hg.smooth_inv.mul hS) d d).div_const 4
  have hgood : ∀ y ∈ {x | x ∈ U ∧ HasNineDirections {k | (x, k) ∈ closure D}},
      S y = f y • g y := by
    rintro y ⟨hy, k, hkD', hki⟩
    have hkD : ∀ i, (y, k i) ∈ closure D := hkD'
    have hnull : ∀ i, quad (g y) (k i) (k i) = 0 := fun i =>
      quad_eq_zero_of_mem_closure hU hg.smooth hy (hkD i) fun p hp => (hC p hp).2.1
    have hSk : ∀ i, quad (S y) (k i) (k i) = 0 := fun i =>
      quad_eq_zero_of_mem_closure hU hS hy (hkD i) fun p hp => by
        rw [hSq, (hC p hp).2.2, sub_self]
    have hg0 : g y ≠ 0 := fun h => hg.det_ne_zero y hy (by simp [h])
    obtain ⟨f₀, hf₀⟩ := proportional_of_nine_directions (hg.symm y hy) hg0 (hSs y hy) hki hnull hSk
    have h1 : f y = f₀ := by
      simp only [f]
      rw [hf₀, raise_trace_metric hg hy]
      ring
    rw [h1, hf₀]
  have hall : ∀ y ∈ U, S y = f y • g y := by
    intro y hy
    ext a b
    have h1 : ContinuousAt (fun z => S z a b - f z * g z a b) y :=
      (((hS a b).sub (hfs.mul (hg.smooth a b))).continuousOn).continuousAt (hU.mem_nhds hy)
    have h2 := eq_zero_of_mem_closure (hD hy) h1 fun z hz => by
      rw [hgood z hz, Matrix.smul_apply, smul_eq_mul, sub_self]
    rw [Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp h2
  rintro ⟨y, v⟩ ⟨hy, hv⟩
  refine ⟨hy, hv, ?_⟩
  have h1 : quad (S y) v v = 0 := by
    have h2 : quad (f y • g y) v v = f y * quad (g y) v v := by
      simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    rw [hall y hy, h2, hv, mul_zero]
  rw [hSq] at h1
  exact sub_eq_zero.mp h1

theorem clausius_on_light_beams_iff_along (hg : IsMetricOn g U) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) {D : Set (Coordinates × Coordinates)}
    (hnull : ∀ p ∈ D, p.1 ∈ U ∧ quad (g p.1) p.2 p.2 = 0)
    (hD : U ⊆ closure {x | x ∈ U ∧ HasNineDirections {k | (x, k) ∈ closure D}})
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnLightBeams g T U ħ η ↔ ClausiusOnLightBeamsAlong g T D U ħ η :=
  ⟨fun h p hp => h p.1 (hnull p hp).1 p.2 (hnull p hp).2,
    clausius_on_light_beams_of_along hg hT hTsymm hD hħ hη⟩

theorem einstein_equation_iff_clausius_in_nine_directions (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0)
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (k : Coordinates → Fin 9 → Coordinates)
    (hnull : ∀ x ∈ U, ∀ i, quad (g x) (k x i) (k x i) = 0)
    (hind : ∀ x ∈ U, LinearIndependent ℝ fun i => vecMulVec (k x i) (k x i)) :
    (∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x) ↔
        ClausiusOnLightBeamsAlong g T {p | p.1 ∈ U ∧ ∃ i, p.2 = k p.1 i} U ħ
          (1 / (4 * G * ħ)) := by
  rw [einstein_equation_iff_clausius_on_light_beams hg hconn hsig hT hTsymm hcons hħ hG]
  refine clausius_on_light_beams_iff_along hg hT hTsymm ?_ (fun x hx => subset_closure
    ⟨hx, k x, fun i => mem_ofPred_eq ▸ subset_closure ⟨hx, i, rfl⟩, hind x hx⟩) hħ (by positivity)
  rintro ⟨x, v⟩ ⟨hx, i, hi⟩
  have hi' : v = k x i := hi
  exact ⟨hx, hi' ▸ hnull x hx i⟩

def nineDirections : Fin 9 → Coordinates :=
  ![![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1],
    ![5, 3, 4, 0], ![5, 3, 0, 4], ![5, 0, 3, 4]]

theorem nineDirections_null (i : Fin 9) :
    quad eta (nineDirections i) (nineDirections i) = 0 := by
  rw [quad_eta]
  fin_cases i <;> norm_num [nineDirections, Jacobson.minkowskiMetric]

theorem nineDirections_independent :
    LinearIndependent ℝ fun i => vecMulVec (nineDirections i) (nineDirections i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e : ∀ a b, ∑ i, c i * (nineDirections i a * nineDirections i b) = 0 := fun a b => by
    have h := congrFun (congrFun hc a) b
    simpa [Matrix.sum_apply, vecMulVec_apply] using h
  have h01 := e 0 1
  have h02 := e 0 2
  have h03 := e 0 3
  have h11 := e 1 1
  have h12 := e 1 2
  have h13 := e 1 3
  have h22 := e 2 2
  have h23 := e 2 3
  have h33 := e 3 3
  simp [Fin.sum_univ_succ, nineDirections] at h01 h02 h03 h11 h12 h13 h22 h23 h33
  intro i
  fin_cases i <;> simp <;> linarith

theorem hasNineDirections_of_isLorentzianAt (h : IsLorentzianAt g x) :
    HasNineDirections {k | quad (g x) k k = 0} := by
  obtain ⟨P, hP, hPg⟩ := h
  refine ⟨fun i => P *ᵥ nineDirections i, fun i => ?_, ?_⟩
  · rw [mem_ofPred_eq, ← quad_congr, hPg]
    exact nineDirections_null i
  · have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
    have hut : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det Pᵀ).mpr
      (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose]))
    let φ := (LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ Pᵀ)
    have hφ : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.mpr fun M N hMN =>
      hut.mul_right_cancel (hu.mul_left_cancel hMN)
    have h1 := nineDirections_independent.map' φ hφ
    convert h1 using 2 with i
    simp [φ, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem exists_injective_choice {ι α : Type*} [Encodable ι] (A : ι → Set α)
    (hA : ∀ i, (A i).Infinite) : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  choose t htA htc using fun i => (hA i).exists_subset_card_eq (Encodable.encode i + 1)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image Encodable.encode hs
      calc s.card ≤ (Finset.range (Encodable.encode m + 1)).card :=
            Finset.card_le_card_of_injOn Encodable.encode
              (fun i hi => by simpa using Nat.lt_succ_of_le (hmax i hi))
              Encodable.encode_injective.injOn
        _ = (t m).card := by rw [Finset.card_range, htc]
        _ ≤ (s.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hm)
  exact ⟨f, hf, fun i => htA i (hft i)⟩

theorem exists_countable_directions (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) :
    ∃ D : Set (Coordinates × Coordinates), D.Countable ∧ InjOn Prod.fst D ∧
      (∀ p ∈ D, p.1 ∈ U ∧ quad (g p.1) p.2 p.2 = 0) ∧
        U ⊆ closure {x | x ∈ U ∧ HasNineDirections {k | (x, k) ∈ closure D}} := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, countable_empty, injOn_empty _, by simp, by simp⟩
  have : Nonempty U := hne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq U
  choose K hK hKi using fun n => hasNineDirections_of_isLorentzianAt (hsig (u n) (u n).property)
  choose b hb using fun (n : ℕ) (i : Fin 9) => exists_lightBeam hg (u n).property (hK n i)
  let A : ℕ × Fin 9 × ℕ → Set Coordinates := fun m =>
    {y | y ∈ (b m.1 m.2.1).domain ∧ dist (u m.1 : Coordinates) y < 1 / ((m.2.2 : ℝ) + 1) ∧
      dist (K m.1 m.2.1) ((b m.1 m.2.1).field y) < 1 / ((m.2.2 : ℝ) + 1)}
  have hA : ∀ m, A m ∈ 𝓝 (u m.1 : Coordinates) := by
    rintro ⟨n, i, r⟩
    have hr : (0 : ℝ) < 1 / ((r : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hd := (b n i).isOpen.mem_nhds (b n i).mem
    have hf : ContinuousAt (b n i).field (u n) := continuousAt_pi.mpr fun a =>
      ((b n i).smooth a).continuousOn.continuousAt hd
    have h1 : ∀ᶠ y in 𝓝 (u n : Coordinates), dist (u n : Coordinates) y < 1 / ((r : ℝ) + 1) := by
      filter_upwards [Metric.ball_mem_nhds (u n : Coordinates) hr] with y hy
      rwa [dist_comm]
    have h2 : ∀ᶠ y in 𝓝 (u n : Coordinates),
        dist (K n i) ((b n i).field y) < 1 / ((r : ℝ) + 1) := by
      have h3 := hf.eventually (Metric.ball_mem_nhds _ hr)
      filter_upwards [h3] with y hy
      rw [(b n i).direction] at hy
      rwa [dist_comm]
    filter_upwards [hd, h1, h2] with y h3 h4 h5
    exact ⟨h3, h4, h5⟩
  obtain ⟨f, hf, hfA⟩ := exists_injective_choice A fun m => infinite_of_mem_nhds _ (hA m)
  refine ⟨range fun m => (f m, (b m.1 m.2.1).field (f m)), countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ h
    rw [hf h]
  · rintro _ ⟨m, rfl⟩
    exact ⟨(b m.1 m.2.1).subset (hfA m).1, (b m.1 m.2.1).null _ (hfA m).1⟩
  · intro x hx
    refine map_mem_closure continuous_subtypeVal (hu ⟨x, hx⟩) ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨(u n).property, K n, fun i => ?_, hKi n⟩
    rw [mem_ofPred_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨(n, i, r), rfl⟩, max_lt ((hfA (n, i, r)).2.1.trans hr)
      ((hfA (n, i, r)).2.2.trans hr)⟩

theorem einstein_equation_iff_clausius_on_countable_list (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) :
    ∃ D : Set (Coordinates × Coordinates), D.Countable ∧ InjOn Prod.fst D ∧
      (∀ p ∈ D, p.1 ∈ U ∧ quad (g p.1) p.2 p.2 = 0) ∧
      ∀ T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ, Smooth U T → (∀ x ∈ U, (T x)ᵀ = T x) →
        (∀ x ∈ U, ∀ e, divergence g T e x = 0) → ∀ ħ G : ℝ, 0 < ħ → 0 < G →
          ((∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
            (8 * Real.pi * G) • T x) ↔
              ClausiusOnLightBeamsAlong g T D U ħ (1 / (4 * G * ħ))) := by
  obtain ⟨D, hc, hinj, hnull, hD⟩ := exists_countable_directions hg hsig
  refine ⟨D, hc, hinj, hnull, fun T hT hTsymm hcons ħ G hħ hG => ?_⟩
  rw [einstein_equation_iff_clausius_on_light_beams hg hconn hsig hT hTsymm hcons hħ hG]
  exact clausius_on_light_beams_iff_along hg hT hTsymm hnull hD hħ (by positivity)

theorem divergence_eta_const (M : Matrix (Fin 4) (Fin 4) ℝ) (e : Fin 4) (x : Coordinates) :
    divergence (fun _ => eta) (fun _ => M) e x = 0 := by
  have h : ∀ i j k, christoffel (fun _ : Coordinates => eta) i j k = fun _ => 0 := by
    intro i j k
    ext y
    simp [christoffel, pd_const]
  simp [divergence, raise, h, pd_const]

theorem eight_directions_never_enough (S : Finset Coordinates) (hS : S.card ≤ 8)
    (hnull : ∀ k ∈ S, quad eta k k = 0) {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M ∧
      (∀ x e, divergence (fun _ => eta) (fun _ => M) e x = 0) ∧
      ClausiusOnLightBeamsAlong (fun _ => eta) (fun _ => M) {p | p.2 ∈ S} univ ħ
        (1 / (4 * G * ħ)) ∧
      ¬ ∃ Λ : ℝ, ∀ x, ricciMatrix (fun _ => eta) x -
        (scalarCurvature (fun _ => eta) x / 2) • eta + Λ • eta = (8 * Real.pi * G) • M := by
  obtain ⟨M, hM, hMS, hMne⟩ := exists_not_proportional eta S hS
  refine ⟨M, hM, fun x e => divergence_eta_const M e x, ?_, ?_⟩
  · have hsm : Smooth univ (fun _ : Coordinates => M) := fun _ _ => contDiffOn_const
    have hη : 0 < 1 / (4 * G * ħ) := by positivity
    rw [clausius_along_iff_null_equation eta_isMetricOn hsm hħ hη]
    rintro ⟨x, k⟩ hk
    refine ⟨mem_univ x, hnull k hk, ?_⟩
    have h0 : quad (0 : Matrix (Fin 4) (Fin 4) ℝ) k k = 0 := by simp [quad]
    change quad (ricciMatrix (fun _ => eta) x) k k = _ * quad M k k
    rw [ricciMatrix_eta_const, hMS k hk, h0, mul_zero]
  · rintro ⟨Λ, hΛ⟩
    have h1 := hΛ 0
    have hs : scalarCurvature (fun _ => eta) (0 : Coordinates) = 0 := by
      simp [scalarCurvature, ricci_eta]
    rw [ricciMatrix_eta_const, hs, zero_div, zero_smul, sub_zero, zero_add] at h1
    have hG0 : (8 * Real.pi * G) ≠ 0 := by positivity
    apply hMne ((8 * Real.pi * G)⁻¹ * Λ)
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hG0, one_smul]

theorem hasNineDirections_or_small (K : Set Coordinates) :
    HasNineDirections K ∨ ∃ S : Finset Coordinates, S.card ≤ 8 ∧ (S : Set Coordinates) ⊆ K ∧
      ∀ B : Matrix (Fin 4) (Fin 4) ℝ, (∀ k ∈ S, quad B k k = 0) → ∀ k ∈ K, quad B k k = 0 := by
  obtain ⟨s, hsK, hspan, hs⟩ := exists_linearIndependent ℝ ((fun k => vecMulVec k k) '' K)
  have hfin : s.Finite := hs.setFinite
  have := hfin.fintype
  choose r hrK hr using fun M : s => hsK M.property
  have hr' : ∀ M : s, vecMulVec (r M) (r M) = (M : Matrix (Fin 4) (Fin 4) ℝ) := hr
  by_cases hcard : 9 ≤ Fintype.card s
  · left
    obtain ⟨e⟩ : Nonempty (Fin 9 ↪ s) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    refine ⟨fun i => r (e i), fun i => hrK (e i), ?_⟩
    simp only [hr']
    exact hs.comp e e.injective
  · right
    classical
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans ?_, ?_, fun B hB k hk => ?_⟩
    · rw [Finset.card_univ]; omega
    · intro k hk
      obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp hk
      exact hrK M
    · rw [← pairing_square]
      have h1 : Submodule.span ℝ s ≤ LinearMap.ker (pairing B) := by
        rw [Submodule.span_le]
        intro M hM
        have h2 := hB (r ⟨M, hM⟩) (Finset.mem_image_of_mem r (Finset.mem_univ _))
        rw [← pairing_square, hr'] at h2
        exact h2
      rw [hspan] at h1
      exact h1 (Submodule.subset_span ⟨k, hk, rfl⟩)

theorem flat_clausius_suffices_iff_nine_directions (K : Set Coordinates)
    (hnull : ∀ k ∈ K, quad eta k k = 0) {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (∀ T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ, Smooth univ T → (∀ x, (T x)ᵀ = T x) →
      (∀ x e, divergence (fun _ => eta) T e x = 0) →
        ClausiusOnLightBeamsAlong (fun _ => eta) T {p | p.2 ∈ K} univ ħ (1 / (4 * G * ħ)) →
          ∃ Λ : ℝ, ∀ x, ricciMatrix (fun _ => eta) x -
            (scalarCurvature (fun _ => eta) x / 2) • eta + Λ • eta = (8 * Real.pi * G) • T x) ↔
      HasNineDirections K := by
  constructor
  · intro h
    refine (hasNineDirections_or_small K).resolve_right ?_
    rintro ⟨S, hS, hSK, hspan⟩
    obtain ⟨M, hM, hdiv, hC, hE⟩ :=
      eight_directions_never_enough S hS (fun k hk => hnull k (hSK hk)) hħ hG
    refine hE (h (fun _ => M) (fun _ _ => contDiffOn_const) (fun _ => hM) hdiv ?_)
    have hsm : Smooth univ (fun _ : Coordinates => M) := fun _ _ => contDiffOn_const
    have hη : 0 < 1 / (4 * G * ħ) := by positivity
    rw [clausius_along_iff_null_equation eta_isMetricOn hsm hħ hη] at hC ⊢
    have hq0 : ∀ k : Coordinates, quad (0 : Matrix (Fin 4) (Fin 4) ℝ) k k = 0 := fun k => by
      simp [quad]
    have hMS : ∀ k ∈ S, quad M k k = 0 := by
      intro k hk
      have h1 := (hC (0, k) hk).2.2
      change quad (ricciMatrix (fun _ => eta) 0) k k = _ * quad M k k at h1
      rw [ricciMatrix_eta_const, hq0] at h1
      have hc : 2 * Real.pi / (ħ * (1 / (4 * G * ħ))) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1.symm).resolve_left hc
    rintro ⟨x, k⟩ hk
    refine ⟨mem_univ x, hnull k hk, ?_⟩
    change quad (ricciMatrix (fun _ => eta) x) k k = _ * quad M k k
    rw [ricciMatrix_eta_const, hq0, hspan M hMS k hk, mul_zero]
  · rintro ⟨k, hk, hki⟩ T hT hTsymm hcons hC
    have hη : 0 < 1 / (4 * G * ħ) := by positivity
    have hlor : ∀ x ∈ (univ : Set Coordinates), IsLorentzianAt (fun _ => eta) x := fun x _ =>
      ⟨1, by simp, by simp⟩
    have h1 := clausius_on_light_beams_of_along eta_isMetricOn hT (fun x _ => hTsymm x)
      (fun x hx => subset_closure ⟨hx, k, fun i => subset_closure (hk i), hki⟩) hħ hη hC
    obtain ⟨Λ, h2⟩ := (einstein_equation_iff_clausius_on_light_beams eta_isMetricOn
      isPreconnected_univ hlor hT (fun x _ => hTsymm x) (fun x _ => hcons x) hħ hG).mpr h1
    exact ⟨Λ, fun x => h2 x (mem_univ x)⟩

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_in_nine_directions
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_in_nine_directions
assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_countable_list
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_countable_list
assert_no_sorry PhysProof.EinsteinFromClausius.flat_clausius_suffices_iff_nine_directions
assert_pure_kernel PhysProof.EinsteinFromClausius.flat_clausius_suffices_iff_nine_directions
assert_no_sorry PhysProof.EinsteinFromClausius.eight_directions_never_enough
assert_pure_kernel PhysProof.EinsteinFromClausius.eight_directions_never_enough
assert_no_sorry PhysProof.EinsteinFromClausius.hasNineDirections_of_isLorentzianAt
assert_pure_kernel PhysProof.EinsteinFromClausius.hasNineDirections_of_isLorentzianAt
