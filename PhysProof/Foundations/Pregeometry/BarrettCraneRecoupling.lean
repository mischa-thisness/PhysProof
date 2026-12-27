import PhysProof.Algebra.LieGroup.SU2Wigner6j

/-! SU(2) CG Exchange, Racah Back-Coupling, and Wigner 9j — CG swap, back-coupling, and 9j. -/

noncomputable section
open scoped BigOperators TensorProduct
namespace PhysProof.Pregeometry
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Recoupling
open PhysProof.SU2RecouplingSpinHalf PhysProof.SU2Wigner6j
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity
open PhysProof.SU2PolynomialTensorIntertwiners PhysProof.SU2PolynomialClebschGordan
open PhysProof.SU2PolynomialUnitaryClebschGordan

private lemma neg_one_pow_mod2 {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  conv_lhs => rw [ha]
  conv_rhs => rw [hb]
  rw [pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

private lemma neg_one_pow_complex_mod2 {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  conv_lhs => rw [ha]
  conv_rhs => rw [hb]
  rw [pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

private lemma entries_comm_apply (n m : ℕ) (w : Vec m ⊗[ℂ] Vec n)
    (j : Fin (m + 1)) (i : Fin (n + 1)) :
    entries n m (TensorProduct.comm ℂ (Vec m) (Vec n) w) j i = entries m n w i j := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.comm_tmul, entries, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Pi.smul_apply, smul_eq_mul]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

private def vecCast {d₁ d₂ : ℕ} (h : d₁ = d₂) : Vec d₁ ≃ₗ[ℂ] Vec d₂ := by
  subst h
  exact LinearEquiv.refl ℂ (Vec d₁)

private lemma vecCast_action {d₁ d₂ : ℕ} (h : d₁ = d₂) (U : SU2) (w : Vec d₁) :
    normalizedAction d₂ U (vecCast h w) = vecCast h (normalizedAction d₁ U w) := by
  subst h
  rfl

private lemma vecCast_basisVector0 {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    vecCast h (SU2PolynomialIrreducibility.basisVector d₁ 0) =
      SU2PolynomialIrreducibility.basisVector d₂ 0 := by
  subst h
  rfl

private lemma vecCast_single {d₁ d₂ : ℕ} (h : d₁ = d₂) (k : ℕ)
    (hk1 : k < d₁ + 1) (hk2 : k < d₂ + 1) :
    vecCast h (Pi.single (⟨k, hk1⟩ : Fin (d₁ + 1)) (1 : ℂ)) =
      Pi.single (⟨k, hk2⟩ : Fin (d₂ + 1)) (1 : ℂ) := by
  subst h
  rfl

private lemma degree_comm (n m r : ℕ) : degree n m r = degree m n r := by
  unfold degree
  omega

private lemma injection_swap (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) :
    injection n m r hn hm v =
      ((-1 : ℂ) ^ r) •
        TensorProduct.comm ℂ (Vec m) (Vec n)
          (injection m n r hm hn (vecCast (degree_comm n m r) v)) := by
  have hdeg : degree n m r = degree m n r := degree_comm n m r
  let f : Representation.IntertwiningMap
      (normalizedRepresentation (degree n m r)) (tensorRepresentation n m) :=
    intertwiner n m r hn hm
  let gMap : Vec (degree n m r) →ₗ[ℂ] Target n m :=
    ((-1 : ℂ) ^ r) •
      ((TensorProduct.comm ℂ (Vec m) (Vec n)).toLinearMap.comp
        ((injection m n r hm hn).comp (vecCast hdeg).toLinearMap))
  let g : Representation.IntertwiningMap
      (normalizedRepresentation (degree n m r)) (tensorRepresentation n m) :=
    { gMap with
      isIntertwining' U := by
        apply LinearMap.ext
        intro w
        change gMap (normalizedAction (degree n m r) U w) =
          TensorProduct.map (normalizedAction n U) (normalizedAction m U) (gMap w)
        dsimp only [gMap, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [← vecCast_action hdeg U w, injection_equivariant m n r hm hn U (vecCast hdeg w),
            map_smul]
        congr 1
        generalize injection m n r hm hn (vecCast hdeg w) = z
        induction z using TensorProduct.inductionOn with
        | tmul a b => simp
        | add a b ha hb => simp [map_add, ha, hb] }
  have hdiff_zero : (f - g) (SU2PolynomialIrreducibility.basisVector (degree n m r) 0) = 0 := by
    apply (entries n m).injective
    ext j i
    change entries n m (f (SU2PolynomialIrreducibility.basisVector (degree n m r) 0) -
      g (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)) j i = 0
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub_eq_zero]
    have hsc : scale n i * scale m j ≠ 0 := mul_ne_zero (scale_ne_zero n i) (scale_ne_zero m j)
    apply mul_right_cancel₀ hsc
    have hL := entries_injection_highest n m r hn hm i j
    have hR := entries_injection_highest m n r hm hn j i
    change entries n m (injection n m r hn hm
      (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)) j i *
        (scale n i * scale m j) =
      entries n m (((-1 : ℂ) ^ r) • TensorProduct.comm ℂ (Vec m) (Vec n)
        (injection m n r hm hn (vecCast hdeg
          (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)))) j i *
        (scale n i * scale m j)
    rw [vecCast_basisVector0 hdeg, map_smul, Pi.smul_apply, Pi.smul_apply, entries_comm_apply,
        smul_eq_mul, mul_assoc, mul_comm (scale n i) (scale m j), hR,
        mul_comm (scale m j) (scale n i), hL]
    split_ifs with h1 h2
    · have hchoose1 : r.choose i.val = r.choose j.val := by
        have hj : j.val = r - i.val := by omega
        rw [hj, Nat.choose_symm (by omega)]
      have hchoose2 : (degree n m r).choose (m - r) = (degree m n r).choose (n - r) := by
        rw [hdeg]
        have hsub : degree m n r - (m - r) = n - r := by unfold degree; omega
        rw [← hsub, Nat.choose_symm (by unfold degree; omega)]
      have hpow : (-1 : ℂ) ^ i.val = (-1 : ℂ) ^ r * (-1 : ℂ) ^ j.val := by
        rw [← pow_add]
        exact neg_one_pow_complex_mod2 (by omega)
      rw [hchoose1, hchoose2, hpow]
      ring
    · omega
    · omega
    · simp
  let _ := normalizedRepresentation_irreducible (degree n m r)
  rcases Representation.IsIrreducible.injective_or_eq_zero (f - g) with hinj | hzero
  · exfalso
    have h0 : SU2PolynomialIrreducibility.basisVector (degree n m r) 0 = 0 :=
      hinj (by rw [hdiff_zero, map_zero])
    have hv := congrFun h0 0
    simp [SU2PolynomialIrreducibility.basisVector] at hv
  · have hv := congrArg (fun T => T v) hzero
    change f v - g v = 0 at hv
    exact sub_eq_zero.mp hv

private lemma normalizationFactor_swap (n m : ℕ) (r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    normalizationFactor n m ⟨r, Nat.lt_succ_of_le (le_min hn hm)⟩ =
      normalizationFactor m n ⟨r, Nat.lt_succ_of_le (le_min hm hn)⟩ := by
  unfold normalizationFactor
  have hg1 := componentGramScalar_eq n m ⟨r, Nat.lt_succ_of_le (le_min hn hm)⟩
  have hg2 := componentGramScalar_eq m n ⟨r, Nat.lt_succ_of_le (le_min hm hn)⟩
  rw [hg1, hg2]
  unfold componentGramFormula degree
  have h1 : n + m - 2 * r = m + n - 2 * r := by omega
  have h2 : n + m - r + 1 = m + n - r + 1 := by omega
  rw [h1, h2]
  congr 2
  congr 1
  push_cast
  ring

private lemma componentMatrix_swap (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (k : ℕ)
    (hk1 : k < degree n m r + 1) (hk2 : k < degree m n r + 1) :
    componentMatrix n m ⟨r, Nat.lt_succ_of_le (le_min hn hm)⟩ (i, j) ⟨k, hk1⟩ =
      (-1 : ℂ) ^ r * componentMatrix m n ⟨r, Nat.lt_succ_of_le (le_min hm hn)⟩ (j, i) ⟨k, hk2⟩ := by
  unfold componentMatrix
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change entries n m (injection n m r hn hm (Pi.single ⟨k, hk1⟩ (1 : ℂ))) j i =
    (-1 : ℂ) ^ r * entries m n (injection m n r hm hn (Pi.single ⟨k, hk2⟩ (1 : ℂ))) i j
  rw [injection_swap n m r hn hm (Pi.single ⟨k, hk1⟩ (1 : ℂ)),
      vecCast_single (degree_comm n m r) k hk1 hk2,
      map_smul, Pi.smul_apply, Pi.smul_apply, entries_comm_apply, smul_eq_mul]

theorem cgEntry_swap (n m k : SpinLabel) (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    cgEntry n m k i j l = (-1 : ℂ) ^ (triHalf n m k) * cgEntry m n k j i l := by
  by_cases h : triangleAdmissible n m k
  · have h' : triangleAdmissible m n k := triangleAdmissible_perm12 h
    rw [cgEntry_of_admissible h, cgEntry_of_admissible h']
    have htri : triHalf n m k = triHalf m n k := by unfold triHalf SpinLabel; omega
    have hn : triHalf n m k ≤ n := by
      obtain ⟨a1, a2, a3, a4⟩ := h; unfold triHalf SpinLabel at *; omega
    have hm : triHalf n m k ≤ m := by
      obtain ⟨a1, a2, a3, a4⟩ := h; unfold triHalf SpinLabel at *; omega
    have hc1 : componentOfAdmissible h = ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hn hm)⟩ :=
      Fin.ext rfl
    have hc2 : componentOfAdmissible h' = ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hm hn)⟩ :=
      Fin.ext htri.symm
    have hdeg1 : degree n m (triHalf n m k) = k := componentDegree_componentOfAdmissible h
    have hdeg2 : degree m n (triHalf n m k) = k := by
      have := componentDegree_componentOfAdmissible h'
      unfold componentDegree at this
      rwa [show (componentOfAdmissible h').val = triHalf n m k from htri.symm] at this
    have hnf : normalizationFactor n m ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hn hm)⟩ =
        normalizationFactor m n ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hm hn)⟩ :=
      normalizationFactor_swap n m (triHalf n m k) hn hm
    unfold cgMatrix
    dsimp only
    have h1 : normalizationFactor n m (componentOfAdmissible h) *
        componentMatrix n m (componentOfAdmissible h) (i, j)
          (Fin.cast (congrArg (· + 1) (componentDegree_componentOfAdmissible h).symm) l) =
        normalizationFactor n m ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hn hm)⟩ *
          componentMatrix n m ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hn hm)⟩ (i, j)
            ⟨l.val, by dsimp only [componentDegree]; rw [hdeg1]; exact l.isLt⟩ := by
      congr 1
    have h2 : normalizationFactor m n (componentOfAdmissible h') *
        componentMatrix m n (componentOfAdmissible h') (j, i)
          (Fin.cast (congrArg (· + 1) (componentDegree_componentOfAdmissible h').symm) l) =
        normalizationFactor m n ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hm hn)⟩ *
          componentMatrix m n ⟨triHalf n m k, Nat.lt_succ_of_le (le_min hm hn)⟩ (j, i)
            ⟨l.val, by dsimp only [componentDegree]; rw [hdeg2]; exact l.isLt⟩ := by
      have hcast : ∀ (r₁ r₂ : Component m n) (hr : r₁ = r₂)
          (p1 : k + 1 = componentDegree m n r₁ + 1) (p2 : l.val < componentDegree m n r₂ + 1),
          normalizationFactor m n r₁ * componentMatrix m n r₁ (j, i) (Fin.cast p1 l) =
            normalizationFactor m n r₂ * componentMatrix m n r₂ (j, i) ⟨l.val, p2⟩ := by
        intro r₁ r₂ hr p1 p2
        subst hr
        rfl
      exact hcast _ _ hc2 _ _
    rw [h1, h2, hnf, componentMatrix_swap n m (triHalf n m k) hn hm i j l.val (by omega) (by omega)]
    ring
  · have h' : ¬ triangleAdmissible m n k := fun ht => h (triangleAdmissible_perm12 ht)
    rw [cgEntry_of_not_admissible h, cgEntry_of_not_admissible h', mul_zero]

private lemma leftTriple_swap12 (a b c x e : SpinLabel)
    (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)) (l : Fin (e + 1)) :
    leftTriple b a c x e j i k l =
      (-1 : ℂ) ^ (triHalf a b x) * leftTriple a b c x e i j k l := by
  unfold leftTriple
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cgEntry_swap a b x i j m]
  have hs : (-1 : ℂ) ^ triHalf a b x * (-1 : ℂ) ^ triHalf a b x = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc cgEntry b a x j i m * cgEntry x c e m k l
      = ((-1 : ℂ) ^ triHalf a b x * (-1 : ℂ) ^ triHalf a b x) *
          (cgEntry b a x j i m * cgEntry x c e m k l) := by rw [hs, one_mul]
    _ = _ := by ring

private lemma rightTriple_eq_leftTriple_rot (a b c p e : SpinLabel)
    (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)) (l : Fin (e + 1)) :
    rightTriple a b c p e i j k l =
      (-1 : ℂ) ^ (triHalf a p e) * leftTriple b c a p e j k i l := by
  unfold rightTriple leftTriple
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cgEntry_swap a p e i m l]
  ring

private lemma rightTriple_swap23 (b a c q e : SpinLabel)
    (j : Fin (b + 1)) (i : Fin (a + 1)) (k : Fin (c + 1)) (l : Fin (e + 1)) :
    rightTriple b a c q e j i k l =
      (-1 : ℂ) ^ (triHalf a c q) * rightTriple b c a q e j k i l := by
  unfold rightTriple
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cgEntry_swap a c q i k m]
  ring

private lemma rightTriple_eq_sum_leftTriple (n₁ n₂ n₃ n₂₃ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l =
      ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
        (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
          leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l := by
  have hlin : ∀ (n₁₂ : ℕ),
      (∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
        leftTriple n₁ n₂ n₃ n₁₂ n j₁ j₂ j₃ l * rightTriple n₁ n₂ n₃ n₂₃ n j₁ j₂ j₃ l) =
      (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) := by
    intro n₁₂
    change recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n n l l = _
    rw [recouplingBlock_eq_scalar, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  by_cases h1 : triangleAdmissible n₂ n₃ n₂₃
  · by_cases h2 : triangleAdmissible n₁ n₂₃ n
    · have hself : ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l =
          ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
              (∑ n₂₃' ∈ clebschGordanRange n₂ n₃,
                (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃' : ℂ) *
                  rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ l) := by
        refine Finset.sum_congr rfl fun n₁₂ _ => ?_
        rw [leftTriple_eq_sum_rightTriple]
      symm
      rw [hself]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hmem : n₂₃ ∈ clebschGordanRange n₂ n₃ :=
        (triangleAdmissible_iff_mem_clebschGordanRange n₂ n₃ n₂₃).mp h1
      rw [Finset.sum_eq_single n₂₃]
      · have horth := recouplingCoeff_orthogonality_left n₁ n₂ n₃ n n₂₃ n₂₃ h1 h2
        simp only [ite_true] at horth
        have horthC : (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
              (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ)) = 1 := by
          exact_mod_cast horth
        calc (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
              (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
                ((recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
                  rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l))
            = (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
                (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
                  (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ)) *
                rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l := by rw [horthC, one_mul]
      · intro n₂₃' _ hne
        have horth := recouplingCoeff_orthogonality_left n₁ n₂ n₃ n n₂₃ n₂₃' h1 h2
        simp only [hne.symm, ite_false] at horth
        have horthC : (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
              (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃' : ℂ)) = 0 := by
          exact_mod_cast horth
        calc (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
              (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
                ((recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃' : ℂ) *
                  rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ l))
            = (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
                (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
                  (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃' : ℂ)) *
                rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ l := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [horthC, zero_mul]
      · intro ha; exact (ha hmem).elim
    · have hl0 : rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l = 0 := by
        unfold rightTriple
        simp [cgEntry_of_not_admissible h2]
      rw [hl0]
      symm
      apply Finset.sum_eq_zero
      intro n₁₂ _
      have hnt : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := fun ht =>
        h2 (triangleAdmissible_perm23 ht.2.1)
      rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnt]
      simp
  · have hl0 : rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l = 0 := by
      unfold rightTriple
      simp [cgEntry_of_not_admissible h1]
    rw [hl0]
    symm
    apply Finset.sum_eq_zero
    intro n₁₂ _
    have hnt : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := fun ht =>
      h1 (triangleAdmissible_perm12 ht.2.2.1)
    rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnt]
    simp

private lemma sum_swap_recoupling (a b c e p q : SpinLabel) :
    (∑ x ∈ clebschGordanRange a b,
      (-1 : ℝ) ^ (triHalf a b x) *
        recouplingCoeff a b c e x p * recouplingCoeff b a c e x q) =
      (-1 : ℝ) ^ (triHalf a p e + triHalf a c q) * recouplingCoeff b c a e p q := by
  apply Complex.ofReal_injective
  push_cast
  let l0 : Fin (e + 1) := ⟨0, Nat.succ_pos e⟩
  let Φ : ℂ := ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
    rightTriple a b c p e i j k l0 * rightTriple b a c q e j i k l0
  have h1 : Φ = (-1 : ℂ) ^ (triHalf a p e + triHalf a c q) * (recouplingCoeff b c a e p q : ℂ) := by
    dsimp only [Φ]
    have hterm : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)),
        rightTriple a b c p e i j k l0 * rightTriple b a c q e j i k l0 =
          (-1 : ℂ) ^ (triHalf a p e + triHalf a c q) *
            (leftTriple b c a p e j k i l0 * rightTriple b c a q e j k i l0) := by
      intro i j k
      rw [rightTriple_eq_leftTriple_rot, rightTriple_swap23, pow_add]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [ofReal_recouplingCoeff]
    unfold recouplingBlock
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have h2 : Φ = ∑ x ∈ clebschGordanRange a b,
      (-1 : ℂ) ^ (triHalf a b x) *
        (recouplingCoeff a b c e x p : ℂ) * (recouplingCoeff b a c e x q : ℂ) := by
    dsimp only [Φ]
    have hexp : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)),
        rightTriple a b c p e i j k l0 * rightTriple b a c q e j i k l0 =
          (∑ x ∈ clebschGordanRange a b,
            (recouplingCoeff a b c e x p : ℂ) * leftTriple a b c x e i j k l0) *
          (∑ x' ∈ clebschGordanRange a b,
            ((-1 : ℂ) ^ (triHalf a b x') * (recouplingCoeff b a c e x' q : ℂ)) *
              leftTriple a b c x' e i j k l0) := by
      intro i j k
      rw [rightTriple_eq_sum_leftTriple a b c p e i j k l0,
          rightTriple_eq_sum_leftTriple b a c q e j i k l0,
          clebschGordanRange_comm b a]
      congr 1
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [leftTriple_swap12 a b c x' e i j k l0]
      ring
    simp_rw [hexp]
    have hreord : (∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
        (∑ x ∈ clebschGordanRange a b,
          (recouplingCoeff a b c e x p : ℂ) * leftTriple a b c x e i j k l0) *
        (∑ x' ∈ clebschGordanRange a b,
          ((-1 : ℂ) ^ (triHalf a b x') * (recouplingCoeff b a c e x' q : ℂ)) *
            leftTriple a b c x' e i j k l0)) =
        ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b,
          (recouplingCoeff a b c e x p : ℂ) *
            ((-1 : ℂ) ^ (triHalf a b x') * (recouplingCoeff b a c e x' q : ℂ)) *
            (∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
              leftTriple a b c x e i j k l0 * leftTriple a b c x' e i j k l0) := by
      let F : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → SpinLabel → SpinLabel → ℂ :=
        fun i j k x x' =>
          (recouplingCoeff a b c e x p : ℂ) * leftTriple a b c x e i j k l0 *
            ((-1 : ℂ) ^ (triHalf a b x') * (recouplingCoeff b a c e x' q : ℂ) *
              leftTriple a b c x' e i j k l0)
      have hstepA : (∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
          (∑ x ∈ clebschGordanRange a b,
            (recouplingCoeff a b c e x p : ℂ) * leftTriple a b c x e i j k l0) *
          (∑ x' ∈ clebschGordanRange a b,
            ((-1 : ℂ) ^ (triHalf a b x') * (recouplingCoeff b a c e x' q : ℂ)) *
              leftTriple a b c x' e i j k l0)) =
          ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
            ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b, F i j k x x' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      have hstepB : (∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
            ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b, F i j k x x') =
          ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b,
            ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1), F i j k x x' := by
        have hp1 : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)),
            (∑ k : Fin (c + 1), ∑ x ∈ clebschGordanRange a b,
              ∑ x' ∈ clebschGordanRange a b, F i j k x x') =
            ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b,
              ∑ k : Fin (c + 1), F i j k x x' := by
          intro i j
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        have hp2 : ∀ (i : Fin (a + 1)),
            (∑ j : Fin (b + 1), ∑ x ∈ clebschGordanRange a b,
              ∑ x' ∈ clebschGordanRange a b, ∑ k : Fin (c + 1), F i j k x x') =
            ∑ x ∈ clebschGordanRange a b, ∑ x' ∈ clebschGordanRange a b,
              ∑ j : Fin (b + 1), ∑ k : Fin (c + 1), F i j k x x' := by
          intro i
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        simp_rw [hp1, hp2]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hstepA, hstepB]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      ring
    rw [hreord]
    refine Finset.sum_congr rfl fun x hx => ?_
    have htri1 : triangleAdmissible a b x :=
      (triangleAdmissible_iff_mem_clebschGordanRange a b x).mpr hx
    by_cases htri2 : triangleAdmissible x c e
    · rw [Finset.sum_eq_single x]
      · rw [leftTriple_orthogonality a b c x x e e l0 l0 htri1 htri2]
        simp only [and_self, ite_true, mul_one]
        ring
      · intro x' _ hne
        rw [leftTriple_orthogonality a b c x x' e e l0 l0 htri1 htri2]
        simp [hne.symm]
      · intro ha; exact (ha hx).elim
    · have hnt : ¬ tetAdmissible a b x c e p := fun ht =>
        htri2 (triangleAdmissible_perm12 (triangleAdmissible_perm23 ht.2.2.2))
      rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnt]
      simp
  rw [← h2, h1]

theorem wigner6j_racah_backcoupling (a b c d p q : SpinLabel) :
    (∑ x ∈ clebschGordanRange a b,
      (-1 : ℝ) ^ ((p + q + x) / 2) * ((x : ℝ) + 1) *
        wigner6j a b x c d p * wigner6j a b x d c q) =
      wigner6j a d p b c q := by
  have hraw := sum_swap_recoupling a b c d p q
  simp_rw [recouplingCoeff_eq_wigner6j] at hraw
  have hpos_p : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hpos_q : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsq_pq : Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hpos_p hpos_q)).ne'
  apply mul_left_cancel₀ hsq_pq
  have hrhs_rew : Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * wigner6j a d p b c q =
      (-1 : ℝ) ^ ((b + c + a + d) / 2) *
        ((-1 : ℝ) ^ ((b + c + a + d) / 2) *
          Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * wigner6j b c p a d q) := by
    have h6 : wigner6j b c p a d q = wigner6j a d p b c q :=
      wigner6j_flip12 a d p b c q
    rw [h6]
    have hsq1 : (-1 : ℝ) ^ ((b + c + a + d) / 2) * (-1 : ℝ) ^ ((b + c + a + d) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * wigner6j a d p b c q
        = ((-1 : ℝ) ^ ((b + c + a + d) / 2) * (-1 : ℝ) ^ ((b + c + a + d) / 2)) *
            (Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * wigner6j a d p b c q) := by
          rw [hsq1, one_mul]
      _ = _ := by ring
  by_cases htet : tetAdmissible a d p b c q
  · have hpar_base : (a + b + c + d) % 2 = 0 := by
      obtain ⟨t1, t2, t3, t4⟩ := htet
      unfold triangleAdmissible SpinLabel at *; omega
    have hlhs_match : Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) *
        (∑ x ∈ clebschGordanRange a b,
          (-1 : ℝ) ^ ((p + q + x) / 2) * ((x : ℝ) + 1) *
            wigner6j a b x c d p * wigner6j a b x d c q) =
        (-1 : ℝ) ^ (triHalf a p d + triHalf a c q + (b + c + a + d) / 2) *
          (∑ x ∈ clebschGordanRange a b,
            (-1 : ℝ) ^ (triHalf a b x) *
              ((-1 : ℝ) ^ ((a + b + c + d) / 2) * Real.sqrt (((x : ℝ) + 1) * ((p : ℝ) + 1)) *
                wigner6j a b x c d p) *
              ((-1 : ℝ) ^ ((b + a + c + d) / 2) * Real.sqrt (((x : ℝ) + 1) * ((q : ℝ) + 1)) *
                wigner6j b a x c d q)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have htri_abx : triangleAdmissible a b x :=
        (triangleAdmissible_iff_mem_clebschGordanRange a b x).mpr hx
      have h6swap : wigner6j b a x c d q = wigner6j a b x d c q := wigner6j_swap12 a b x d c q
      rw [h6swap]
      have hsqrt : Real.sqrt (((x : ℝ) + 1) * ((p : ℝ) + 1)) *
            Real.sqrt (((x : ℝ) + 1) * ((q : ℝ) + 1)) =
          Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * ((x : ℝ) + 1) := by
        have hx1 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
        rw [← Real.sqrt_mul (by positivity),
            show ((x : ℝ) + 1) * ((p : ℝ) + 1) * (((x : ℝ) + 1) * ((q : ℝ) + 1)) =
              ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((x : ℝ) + 1) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hx1]
      have hpar_sign :
          ((p + q + x) / 2) % 2 =
            (triHalf a p d + triHalf a c q + (b + c + a + d) / 2 +
              triHalf a b x + (a + b + c + d) / 2 + (b + a + c + d) / 2) % 2 := by
        obtain ⟨t1, t2, t3, t4⟩ := htet
        obtain ⟨x1, x2, x3, x4⟩ := htri_abx
        unfold triHalf triangleAdmissible SpinLabel at *
        omega
      have hsgn : (-1 : ℝ) ^ ((p + q + x) / 2) =
          (-1 : ℝ) ^ (triHalf a p d + triHalf a c q + (b + c + a + d) / 2) *
            (-1 : ℝ) ^ (triHalf a b x) *
            (-1 : ℝ) ^ ((a + b + c + d) / 2) * (-1 : ℝ) ^ ((b + a + c + d) / 2) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact neg_one_pow_mod2 hpar_sign
      calc Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) *
            ((-1 : ℝ) ^ ((p + q + x) / 2) * ((x : ℝ) + 1) *
              wigner6j a b x c d p * wigner6j a b x d c q)
          = (-1 : ℝ) ^ ((p + q + x) / 2) *
              (Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * ((x : ℝ) + 1)) *
              wigner6j a b x c d p * wigner6j a b x d c q := by ring
        _ = _ := by rw [← hsqrt, hsgn]; ring
    rw [hlhs_match, hraw, hrhs_rew]
    have hsq2 : (-1 : ℝ) ^ (triHalf a p d + triHalf a c q + (b + c + a + d) / 2) *
        (-1 : ℝ) ^ (triHalf a p d + triHalf a c q) = (-1 : ℝ) ^ ((b + c + a + d) / 2) := by
      rw [pow_add (a := (-1 : ℝ)) (triHalf a p d + triHalf a c q)]
      have hc : (-1 : ℝ) ^ (triHalf a p d + triHalf a c q) *
          (-1 : ℝ) ^ (triHalf a p d + triHalf a c q) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc _ = ((-1 : ℝ) ^ (triHalf a p d + triHalf a c q) *
              (-1 : ℝ) ^ (triHalf a p d + triHalf a c q)) *
            (-1 : ℝ) ^ ((b + c + a + d) / 2) := by ring
        _ = _ := by rw [hc, one_mul]
    calc _ = ((-1 : ℝ) ^ (triHalf a p d + triHalf a c q + (b + c + a + d) / 2) *
            (-1 : ℝ) ^ (triHalf a p d + triHalf a c q)) *
          ((-1 : ℝ) ^ ((b + c + a + d) / 2) *
            Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) * wigner6j b c p a d q) := by ring
      _ = _ := by rw [hsq2]
  · rw [wigner6j_eq_zero_of_not_tetAdmissible htet, mul_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro x _
    have hzero : wigner6j a b x c d p = 0 ∨ wigner6j a b x d c q = 0 := by
      by_contra hnz
      push Not at hnz
      have ht1 : tetAdmissible a b x c d p := by
        by_contra h1; exact hnz.1 (wigner6j_eq_zero_of_not_tetAdmissible h1)
      have ht2 : tetAdmissible a b x d c q := by
        by_contra h2; exact hnz.2 (wigner6j_eq_zero_of_not_tetAdmissible h2)
      exact htet ⟨ht1.2.1, ht2.2.1, triangleAdmissible_perm12 ht2.2.2.1,
        triangleAdmissible_perm12 ht1.2.2.1⟩
    rcases hzero with hz | hz <;> simp [hz]

def wigner9j (a b c d e f g h i : SpinLabel) : ℝ :=
  ∑ m ∈ clebschGordanRange a i,
    (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
      wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b

theorem wigner9j_eq_sum_range_bf (a b c d e f g h i : SpinLabel) :
    wigner9j a b c d e f g h i =
      ∑ m ∈ clebschGordanRange b f,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
  unfold wigner9j
  let S : Finset SpinLabel := clebschGordanRange a i ∪ clebschGordanRange b f
  have h1 : (∑ m ∈ clebschGordanRange a i,
      (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
        wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b) =
      ∑ m ∈ S,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
    apply Finset.sum_subset Finset.subset_union_left
    intro m _ hnot
    have hnt : ¬ tetAdmissible a d g h i m := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange a i m).mp ht.2.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  have h2 : (∑ m ∈ clebschGordanRange b f,
      (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
        wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b) =
      ∑ m ∈ S,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
    apply Finset.sum_subset Finset.subset_union_right
    intro m _ hnot
    have hnt : ¬ tetAdmissible b e h d m f := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange b f m).mp
        (triangleAdmissible_perm23 ht.2.1))
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  rw [h1, h2]

theorem wigner9j_eq_sum_range_dh (a b c d e f g h i : SpinLabel) :
    wigner9j a b c d e f g h i =
      ∑ m ∈ clebschGordanRange d h,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
  unfold wigner9j
  let S : Finset SpinLabel := clebschGordanRange a i ∪ clebschGordanRange d h
  have h1 : (∑ m ∈ clebschGordanRange a i,
      (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
        wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b) =
      ∑ m ∈ S,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
    apply Finset.sum_subset Finset.subset_union_left
    intro m _ hnot
    have hnt : ¬ tetAdmissible a d g h i m := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange a i m).mp ht.2.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  have h2 : (∑ m ∈ clebschGordanRange d h,
      (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
        wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b) =
      ∑ m ∈ S,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b := by
    apply Finset.sum_subset Finset.subset_union_right
    intro m _ hnot
    have hnt : ¬ tetAdmissible a d g h i m := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange d h m).mp
        (triangleAdmissible_perm12 ht.2.2.1))
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  rw [h1, h2]

theorem wigner9j_transpose (a b c d e f g h i : SpinLabel) :
    wigner9j a d g b e h c f i = wigner9j a b c d e f g h i := by
  unfold wigner9j
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : wigner6j a b c f i m = wigner6j c f i m a b := by
    calc wigner6j a b c f i m
        = wigner6j c b a m i f := (wigner6j_swap13 a b c f i m).symm
      _ = wigner6j c i f m b a := (wigner6j_flip23 c b a m i f).symm
      _ = wigner6j c f i m a b := (wigner6j_swap23 c i f m b a).symm
  have h2 : wigner6j d e f b m h = wigner6j b e h d m f :=
    (wigner6j_flip13 d e f b m h).symm
  have h3 : wigner6j g h i m a d = wigner6j a d g h i m := by
    calc wigner6j g h i m a d
        = wigner6j g a d m h i := (wigner6j_flip23 g h i m a d).symm
      _ = wigner6j a d g h i m := (wigner6j_cycle_cols g a d m h i).symm
  rw [h1, h2, h3]
  ring

private lemma wigner9j_eq_zero_of_not_adm {a b c d e f g h i : SpinLabel}
    (hnadm : ¬ (triangleAdmissible a b c ∧ triangleAdmissible d e f ∧ triangleAdmissible g h i ∧
      triangleAdmissible a d g ∧ triangleAdmissible b e h ∧ triangleAdmissible c f i)) :
    wigner9j a b c d e f g h i = 0 := by
  unfold wigner9j
  apply Finset.sum_eq_zero
  intro m _
  by_cases h1 : tetAdmissible a d g h i m
  · by_cases h2 : tetAdmissible b e h d m f
    · by_cases h3 : tetAdmissible c f i m a b
      · exfalso
        exact hnadm ⟨triangleAdmissible_rot h3.2.1, h2.2.2.1,
          triangleAdmissible_rot (triangleAdmissible_rot h1.2.2.2), h1.1, h2.1, h3.1⟩
      · rw [wigner6j_eq_zero_of_not_tetAdmissible h3]; ring
    · rw [wigner6j_eq_zero_of_not_tetAdmissible h2]; ring
  · rw [wigner6j_eq_zero_of_not_tetAdmissible h1]; ring

theorem wigner9j_swap_col23 (a b c d e f g h i : SpinLabel) :
    wigner9j a c b d f e g i h =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  by_cases hadm : triangleAdmissible a b c ∧ triangleAdmissible d e f ∧
      triangleAdmissible g h i ∧ triangleAdmissible a d g ∧
      triangleAdmissible b e h ∧ triangleAdmissible c f i
  · obtain ⟨hr1, hr2, hr3, hc1, hc2, hc3⟩ := hadm
    rw [wigner9j_eq_sum_range_dh a b c d e f g h i]
    have hstep1 : ∀ m ∈ clebschGordanRange d h,
        wigner6j a d g h i m =
          ∑ k ∈ clebschGordanRange a h,
            (-1 : ℝ) ^ ((m + g + k) / 2) * ((k : ℝ) + 1) *
              wigner6j a h k d i m * wigner6j a h k i d g := by
      intro m _
      have hrb := wigner6j_racah_backcoupling a h d i m g
      have hsym : wigner6j a i m h d g = wigner6j a d g h i m :=
        (wigner6j_flip23 a i m h d g).symm
      rw [hsym] at hrb
      exact hrb.symm
    have hexp : (∑ m ∈ clebschGordanRange d h,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b) =
        ∑ k ∈ clebschGordanRange a h,
          ((k : ℝ) + 1) * wigner6j a h k i d g *
            (∑ m ∈ clebschGordanRange d h,
              (-1 : ℝ) ^ (m + (m + g + k) / 2) * ((m : ℝ) + 1) *
                wigner6j h d m f b e * wigner6j f b m a i c * wigner6j a i m d h k) := by
      calc _ = ∑ m ∈ clebschGordanRange d h,
            ∑ k ∈ clebschGordanRange a h,
              (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
                ((-1 : ℝ) ^ ((m + g + k) / 2) * ((k : ℝ) + 1) *
                  wigner6j a h k d i m * wigner6j a h k i d g) *
                wigner6j b e h d m f * wigner6j c f i m a b := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hstep1 m hm, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ k ∈ clebschGordanRange a h, ∑ m ∈ clebschGordanRange d h,
              ((k : ℝ) + 1) * wigner6j a h k i d g *
                ((-1 : ℝ) ^ (m + (m + g + k) / 2) * ((m : ℝ) + 1) *
                  wigner6j h d m f b e * wigner6j f b m a i c * wigner6j a i m d h k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
            have h6a : wigner6j a h k d i m = wigner6j a i m d h k :=
              (wigner6j_flip23 a h k d i m).symm
            have h6b : wigner6j b e h d m f = wigner6j h d m f b e := by
              calc wigner6j b e h d m f
                  = wigner6j h e b f m d := (wigner6j_swap13 b e h d m f).symm
                _ = wigner6j h m d f e b := (wigner6j_flip23 h e b f m d).symm
                _ = wigner6j h d m f b e := (wigner6j_swap23 h m d f e b).symm
            have h6c : wigner6j c f i m a b = wigner6j f b m a i c := by
              calc wigner6j c f i m a b
                  = wigner6j f c i a m b := (wigner6j_swap12 c f i m a b).symm
                _ = wigner6j f m b a c i := (wigner6j_flip23 f c i a m b).symm
                _ = wigner6j f b m a i c := (wigner6j_swap23 f m b a c i).symm
            rw [h6a, h6b, h6c, pow_add]
            ring
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
    rw [hexp, Finset.mul_sum]
    unfold wigner9j
    refine Finset.sum_congr rfl fun k hk => ?_
    have htri_ahk : triangleAdmissible a h k :=
      (triangleAdmissible_iff_mem_clebschGordanRange a h k).mpr hk
    have hbe := wigner6j_biedenharn_elliott_dlmf h d f b a i e c k
    have hbe_sum : (∑ m ∈ clebschGordanRange d h,
        (-1 : ℝ) ^ (m + (m + g + k) / 2) * ((m : ℝ) + 1) *
          wigner6j h d m f b e * wigner6j f b m a i c * wigner6j a i m d h k) =
        (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2 + k) *
          (wigner6j e c k a h b * wigner6j e c k i d f) := by
      rw [clebschGordanRange_comm d h, hbe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have htri_hdm : triangleAdmissible h d m :=
        (triangleAdmissible_iff_mem_clebschGordanRange h d m).mpr hm
      have hpar : (m + (m + g + k) / 2) % 2 =
          (((a + b + c + d + e + f + g + h + i) / 2 + k) +
            (h + d + f + b + a + i + e + c + k + m) / 2) % 2 := by
        obtain ⟨a1, a2, a3, a4⟩ := hr1; obtain ⟨b1, b2, b3, b4⟩ := hr2
        obtain ⟨c1, c2, c3, c4⟩ := hr3; obtain ⟨d1, d2, d3, d4⟩ := hc1
        obtain ⟨e1, e2, e3, e4⟩ := hc2; obtain ⟨f1, f2, f3, f4⟩ := hc3
        obtain ⟨k1, k2, k3, k4⟩ := htri_ahk; obtain ⟨m1, m2, m3, m4⟩ := htri_hdm
        unfold SpinLabel at *
        omega
      have hsgn : (-1 : ℝ) ^ (m + (m + g + k) / 2) =
          (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2 + k) *
            (-1 : ℝ) ^ ((h + d + f + b + a + i + e + c + k + m) / 2) := by
        rw [← pow_add]
        exact neg_one_pow_mod2 hpar
      rw [hsgn]
      ring
    rw [hbe_sum]
    have hs1 : wigner6j a d g i h k = wigner6j a h k i d g :=
      (wigner6j_flip23 a d g i h k).symm
    have hs2 : wigner6j c f i d k e = wigner6j e c k i d f := by
      calc wigner6j c f i d k e
          = wigner6j c k e d f i := (wigner6j_flip23 c f i d k e).symm
        _ = wigner6j e k c i f d := (wigner6j_swap13 c k e d f i).symm
        _ = wigner6j e c k i d f := (wigner6j_swap23 e k c i f d).symm
    have hs3 : wigner6j b e h k a c = wigner6j e c k a h b := by
      calc wigner6j b e h k a c
          = wigner6j e b h a k c := (wigner6j_swap12 b e h k a c).symm
        _ = wigner6j e k c a b h := (wigner6j_flip23 e b h a k c).symm
        _ = wigner6j e c k a h b := (wigner6j_swap23 e k c a b h).symm
    rw [hs1, hs2, hs3, pow_add]
    have hsq : (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ k * ((k : ℝ) + 1) * wigner6j a h k i d g *
          wigner6j e c k i d f * wigner6j e c k a h b
        = ((-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
            (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2)) *
          ((-1 : ℝ) ^ k * ((k : ℝ) + 1) * wigner6j a h k i d g *
            wigner6j e c k i d f * wigner6j e c k a h b) := by rw [hsq, one_mul]
      _ = _ := by ring
  · have hadm2 : ¬ (triangleAdmissible a c b ∧ triangleAdmissible d f e ∧
        triangleAdmissible g i h ∧ triangleAdmissible a d g ∧
        triangleAdmissible c f i ∧ triangleAdmissible b e h) := fun h2 =>
      hadm ⟨triangleAdmissible_perm23 h2.1, triangleAdmissible_perm23 h2.2.1,
        triangleAdmissible_perm23 h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2, h2.2.2.2.2.1⟩
    rw [wigner9j_eq_zero_of_not_adm hadm, wigner9j_eq_zero_of_not_adm hadm2, mul_zero]

theorem wigner9j_sq_swap_col23 (a b c d e f g h i : SpinLabel) :
    (wigner9j a c b d f e g i h) ^ 2 = (wigner9j a b c d e f g h i) ^ 2 := by
  rw [wigner9j_swap_col23, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

theorem wigner9j_zero_top_left (b d e f h i : SpinLabel) :
    wigner9j 0 b b d e f d h i =
      (-1 : ℝ) ^ (i + triPeri d i h + triPeri b i f) *
        Real.sqrt (1 / (((b : ℝ) + 1) * ((d : ℝ) + 1))) * wigner6j b f i d h e := by
  unfold wigner9j
  have hcg0 : clebschGordanRange 0 i = {i} := by
    ext m
    rw [← triangleAdmissible_iff_mem_clebschGordanRange, Finset.mem_singleton]
    unfold triangleAdmissible SpinLabel
    omega
  rw [hcg0, Finset.sum_singleton]
  have h6mid : wigner6j b e h d i f = wigner6j b f i d h e := by
    calc wigner6j b e h d i f
        = wigner6j b i f d e h := (wigner6j_flip23 b e h d i f).symm
      _ = wigner6j b f i d h e := (wigner6j_swap23 b i f d e h).symm
  by_cases htet : tetAdmissible b f i d h e
  · have h1 : triangleAdmissible d i h := triangleAdmissible_perm23 htet.2.2.2
    have h2 : triangleAdmissible b i f := triangleAdmissible_perm23 htet.1
    have hw1 : wigner6j 0 d d h i i =
        (-1 : ℝ) ^ (triPeri d i h) * Real.sqrt (1 / (((d : ℝ) + 1) * ((i : ℝ) + 1))) :=
      wigner6j_zero_left h1
    have hsym3 : wigner6j b f i i 0 b = wigner6j 0 b b f i i := by
      calc wigner6j b f i i 0 b
          = wigner6j f b i 0 i b := (wigner6j_swap12 b f i i 0 b).symm
        _ = wigner6j 0 i i f b b := (wigner6j_flip12 f b i 0 i b).symm
        _ = wigner6j 0 b b f i i := (wigner6j_flip23 0 i i f b b).symm
    have hw3 : wigner6j b f i i 0 b =
        (-1 : ℝ) ^ (triPeri b i f) * Real.sqrt (1 / (((b : ℝ) + 1) * ((i : ℝ) + 1))) := by
      rw [hsym3]
      exact wigner6j_zero_left h2
    rw [hw1, hw3, h6mid]
    have hsq : ((i : ℝ) + 1) *
        (Real.sqrt (1 / (((d : ℝ) + 1) * ((i : ℝ) + 1))) *
          Real.sqrt (1 / (((b : ℝ) + 1) * ((i : ℝ) + 1)))) =
        Real.sqrt (1 / (((b : ℝ) + 1) * ((d : ℝ) + 1))) := by
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [← Real.sqrt_mul (by positivity)]
      have heq : 1 / (((d : ℝ) + 1) * ((i : ℝ) + 1)) * (1 / (((b : ℝ) + 1) * ((i : ℝ) + 1))) =
          1 / (((b : ℝ) + 1) * ((d : ℝ) + 1)) * (1 / ((i : ℝ) + 1) ^ 2) := by
        field_simp
      rw [heq, Real.sqrt_mul (by positivity),
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) (((i : ℝ) + 1) ^ 2),
          Real.sqrt_one, Real.sqrt_sq hi.le]
      field_simp
    calc (-1 : ℝ) ^ i * ((i : ℝ) + 1) *
          ((-1 : ℝ) ^ triPeri d i h * Real.sqrt (1 / (((d : ℝ) + 1) * ((i : ℝ) + 1)))) *
          wigner6j b f i d h e *
          ((-1 : ℝ) ^ triPeri b i f * Real.sqrt (1 / (((b : ℝ) + 1) * ((i : ℝ) + 1))))
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ triPeri d i h * (-1 : ℝ) ^ triPeri b i f) *
          (((i : ℝ) + 1) * (Real.sqrt (1 / (((d : ℝ) + 1) * ((i : ℝ) + 1))) *
            Real.sqrt (1 / (((b : ℝ) + 1) * ((i : ℝ) + 1))))) *
          wigner6j b f i d h e := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hsq]
  · rw [h6mid, wigner6j_eq_zero_of_not_tetAdmissible htet]
    ring

theorem wigner9j_sq_zero_top_left (b d e f h i : SpinLabel) :
    (wigner9j 0 b b d e f d h i) ^ 2 =
      (wigner6j b f i d h e) ^ 2 / (((b : ℝ) + 1) * ((d : ℝ) + 1)) := by
  rw [wigner9j_zero_top_left, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  norm_num
  field_simp

assert_pure_kernel cgEntry_swap
assert_pure_kernel wigner6j_racah_backcoupling
assert_pure_kernel wigner9j
assert_pure_kernel wigner9j_eq_sum_range_bf
assert_pure_kernel wigner9j_eq_sum_range_dh
assert_pure_kernel wigner9j_transpose
assert_pure_kernel wigner9j_swap_col23
assert_pure_kernel wigner9j_sq_swap_col23
assert_pure_kernel wigner9j_zero_top_left
assert_pure_kernel wigner9j_sq_zero_top_left

assert_no_sorry cgEntry_swap
assert_no_sorry wigner6j_racah_backcoupling
assert_no_sorry wigner9j_eq_sum_range_bf
assert_no_sorry wigner9j_eq_sum_range_dh
assert_no_sorry wigner9j_transpose
assert_no_sorry wigner9j_swap_col23
assert_no_sorry wigner9j_sq_swap_col23
assert_no_sorry wigner9j_zero_top_left
assert_no_sorry wigner9j_sq_zero_top_left

end PhysProof.Pregeometry
