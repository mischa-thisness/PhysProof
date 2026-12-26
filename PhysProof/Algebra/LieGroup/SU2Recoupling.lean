import PhysProof.Algebra.LieGroup.SU2PolynomialUnitaryClebschGordan
import PhysProof.Algebra.LieGroup.SU2Racah6j

/-! SU(2) Unitary Recoupling and Biedenharn–Elliott Identity — Concrete three-fold and four-fold SU(2) recoupling matrices from polynomial Clebsch–Gordan intertwiners, yielding orthogonality and the pentagon identity. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Recoupling
open PhysProof.SU2Irreps PhysProof.SU2Racah6j
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity
open PhysProof.SU2PolynomialTensorIntertwiners PhysProof.SU2PolynomialClebschGordan
open PhysProof.SU2PolynomialUnitaryClebschGordan

private def barHom : Poly →+* Poly := MvPolynomial.map (starRingEnd ℂ)

private theorem barHom_eq_bar (p : Poly) : barHom p = bar p := rfl

private def biBar : BiPoly →+* BiPoly := MvPolynomial.map barHom

private theorem coeff_biBar (p : BiPoly) (e d : Fin 2 →₀ ℕ) :
    ((biBar p).coeff e).coeff d = starRingEnd ℂ ((p.coeff e).coeff d) := by
  simp [biBar, barHom, MvPolynomial.coeff_map]

private theorem biBar_pair (p q : Poly) : biBar (pair p q) = pair (bar p) (bar q) := by
  have hmap : biBar.comp (MvPolynomial.map MvPolynomial.C) =
      (MvPolynomial.map MvPolynomial.C).comp barHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [biBar, barHom]
    · intro i; simp [biBar, barHom]
  simp only [pair, map_mul]
  have h1 : biBar (MvPolynomial.C p) = MvPolynomial.C (bar p) := by
    simp [biBar, barHom_eq_bar]
  have h2 : biBar (MvPolynomial.map MvPolynomial.C q) = MvPolynomial.map MvPolynomial.C (bar q) :=
    RingHom.congr_fun hmap q
  rw [h1, h2]

private theorem bar_X (i : Fin 2) : bar (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [bar]

private theorem biBar_delta : biBar delta = delta := by
  simp [delta, biBar_pair, bar_X]

private theorem bar_monomialVector (n : ℕ) (k : Fin (n + 1)) :
    bar (monomialVector n k).val = (monomialVector n k).val := by
  simp [monomialVector_coe, bar_X]

private theorem biBar_polarizationSubstitution (p : Poly) :
    Polynomial.map biBar (polarizationSubstitution p) = polarizationSubstitution (bar p) := by
  have h : (Polynomial.mapRingHom biBar).comp polarizationSubstitution.toRingHom =
      polarizationSubstitution.toRingHom.comp barHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Polynomial.map biBar (polarizationSubstitution (MvPolynomial.C c)) =
        polarizationSubstitution (barHom (MvPolynomial.C c))
      simp [polarizationSubstitution, barHom, biBar, Polynomial.map_C]
    · intro i
      change Polynomial.map biBar (polarizationSubstitution (MvPolynomial.X i)) =
        polarizationSubstitution (barHom (MvPolynomial.X i))
      simp [polarizationSubstitution, barHom, biBar, Polynomial.map_C]
  exact RingHom.congr_fun h p

private theorem biBar_polarization (b : ℕ) (p : Poly) :
    biBar (polarization b p) = polarization b (bar p) := by
  have h := congrArg (fun F : Polynomial BiPoly => F.coeff b)
    (biBar_polarizationSubstitution p)
  simpa [polarization, Polynomial.coeff_map] using h

theorem cgMatrix_conj (n m : ℕ) (ij : ProductIndex n m) (rk : CoupledIndex n m) :
    starRingEnd ℂ (cgMatrix n m ij rk) = cgMatrix n m ij rk := by
  rcases ij with ⟨i, j⟩
  rcases rk with ⟨r, k⟩
  unfold componentDegree at k
  rw [cgMatrix, map_mul, show starRingEnd ℂ (normalizationFactor n m r) =
      normalizationFactor n m r from normalizationFactor_star n m r]
  congr 1
  have hcomp : componentMatrix n m r (i, j) k =
      entries n m (injection n m r (component_le_left n m r) (component_le_right n m r)
        (SU2PolynomialIrreducibility.basisVector (degree n m r) k)) j i := rfl
  rw [hcomp, entries_injection_basis, map_div₀, map_mul, map_mul,
      star_scale, star_scale, star_scale]
  congr 2
  rw [← coeff_biBar, map_mul, map_pow, biBar_delta, biBar_polarization, bar_monomialVector]

theorem cgMatrix_star (n m : ℕ) (ij : ProductIndex n m) (rk : CoupledIndex n m) :
    star (cgMatrix n m ij rk) = cgMatrix n m ij rk :=
  cgMatrix_conj n m ij rk

theorem cgMatrix_im (n m : ℕ) (ij : ProductIndex n m) (rk : CoupledIndex n m) :
    (cgMatrix n m ij rk).im = 0 :=
  Complex.conj_eq_iff_im.mp (cgMatrix_conj n m ij rk)

def componentOfAdmissible {n m k : ℕ} (h : triangleAdmissible n m k) : Component n m :=
  ⟨(n + m - k) / 2, by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold SpinLabel at *
    omega⟩

theorem componentDegree_componentOfAdmissible {n m k : ℕ} (h : triangleAdmissible n m k) :
    componentDegree n m (componentOfAdmissible h) = k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only [componentDegree, degree, componentOfAdmissible]
  unfold SpinLabel at *
  omega

theorem component_triangleAdmissible (n m : ℕ) (r : Component n m) :
    triangleAdmissible n m (componentDegree n m r) :=
  (triangleAdmissible_iff_mem_clebschGordanRange n m _).mpr
    ((mem_clebschGordanRange_iff n m _).mpr ⟨r, rfl⟩)

theorem componentOfAdmissible_componentDegree (n m : ℕ) (r : Component n m) :
    componentOfAdmissible (component_triangleAdmissible n m r) = r :=
  componentDegree_injective n m (componentDegree_componentOfAdmissible _)

private theorem coupledIndex_ext {n m : ℕ} {r₁ r₂ : Component n m}
    {l₁ : Fin (componentDegree n m r₁ + 1)} {l₂ : Fin (componentDegree n m r₂ + 1)}
    (hr : r₁ = r₂) (hl : l₁.val = l₂.val) :
    (⟨r₁, l₁⟩ : CoupledIndex n m) = ⟨r₂, l₂⟩ := by
  subst hr
  exact congrArg (Sigma.mk r₁) (Fin.ext hl)

def cgEntry (n m k : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) : ℂ :=
  if h : triangleAdmissible n m k then
    cgMatrix n m (i, j)
      ⟨componentOfAdmissible h, l.cast (by rw [componentDegree_componentOfAdmissible h])⟩
  else 0

theorem cgEntry_of_admissible {n m k : ℕ} (h : triangleAdmissible n m k)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    cgEntry n m k i j l =
      cgMatrix n m (i, j)
        ⟨componentOfAdmissible h, l.cast (by rw [componentDegree_componentOfAdmissible h])⟩ := by
  unfold cgEntry
  simp [h]

theorem cgEntry_of_not_admissible {n m k : ℕ} (h : ¬ triangleAdmissible n m k)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    cgEntry n m k i j l = 0 := by
  unfold cgEntry
  simp [h]

theorem cgEntry_of_component (n m : ℕ) (r : Component n m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (componentDegree n m r + 1)) :
    cgEntry n m (componentDegree n m r) i j l = cgMatrix n m (i, j) ⟨r, l⟩ := by
  have h := component_triangleAdmissible n m r
  rw [cgEntry_of_admissible h]
  congr 1
  exact coupledIndex_ext (componentOfAdmissible_componentDegree n m r) (by simp)

theorem cgEntry_conj (n m k : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    starRingEnd ℂ (cgEntry n m k i j l) = cgEntry n m k i j l := by
  unfold cgEntry
  split_ifs with h
  · exact cgMatrix_conj n m _ _
  · simp

theorem cgEntry_star (n m k : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    star (cgEntry n m k i j l) = cgEntry n m k i j l :=
  cgEntry_conj n m k i j l

theorem cgEntry_orthogonality (n m k k' : ℕ) (l : Fin (k + 1)) (l' : Fin (k' + 1))
    (hk : triangleAdmissible n m k) :
    (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      cgEntry n m k i j l * cgEntry n m k' i j l') =
      if k = k' ∧ l.val = l'.val then 1 else 0 := by
  by_cases hk' : triangleAdmissible n m k'
  · let r := componentOfAdmissible hk
    let r' := componentOfAdmissible hk'
    have hr : componentDegree n m r = k := componentDegree_componentOfAdmissible hk
    have hr' : componentDegree n m r' = k' := componentDegree_componentOfAdmissible hk'
    let lf : Fin (componentDegree n m r + 1) := l.cast (by rw [hr])
    let lf' : Fin (componentDegree n m r' + 1) := l'.cast (by rw [hr'])
    have hmul := congrFun (congrFun (cgMatrix_conjTranspose_mul n m) ⟨r, lf⟩) ⟨r', lf'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at hmul
    have hsum : (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        cgEntry n m k i j l * cgEntry n m k' i j l') =
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          star (cgMatrix n m (i, j) ⟨r, lf⟩) * cgMatrix n m (i, j) ⟨r', lf'⟩ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [cgMatrix_star, cgEntry_of_admissible hk, cgEntry_of_admissible hk']
    rw [hsum, hmul]
    by_cases hcond : k = k' ∧ l.val = l'.val
    · have heq : (⟨r, lf⟩ : CoupledIndex n m) = ⟨r', lf'⟩ :=
        coupledIndex_ext (componentDegree_injective n m (hr.trans (hcond.1.trans hr'.symm)))
          (by simpa [lf, lf'] using hcond.2)
      simp [hcond, heq]
    · have hne : (⟨r, lf⟩ : CoupledIndex n m) ≠ ⟨r', lf'⟩ := by
        intro heq
        apply hcond
        have hr_eq : r = r' := congrArg Sigma.fst heq
        have hk_eq : k = k' := hr.symm.trans ((congrArg (componentDegree n m) hr_eq).trans hr')
        have hl_eq : l.val = l'.val := by
          have hval := congrArg (fun x : CoupledIndex n m => x.2.val) heq
          simpa [lf, lf'] using hval
        exact ⟨hk_eq, hl_eq⟩
      simp [hcond, hne]
  · have hne : k ≠ k' := fun h => hk' (h ▸ hk)
    have hcond : ¬ (k = k' ∧ l.val = l'.val) := fun h => hne h.1
    simp only [hcond, ite_false]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [cgEntry_of_not_admissible hk', mul_zero]

theorem cgEntry_completeness (n m : ℕ) (i i' : Fin (n + 1)) (j j' : Fin (m + 1)) :
    (∑ k ∈ clebschGordanRange n m, ∑ l : Fin (k + 1),
      cgEntry n m k i j l * cgEntry n m k i' j' l) =
      if i = i' ∧ j = j' then 1 else 0 := by
  have hmul := congrFun (congrFun (cgMatrix_mul_conjTranspose n m) (i, j)) (i', j')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_sigma, Prod.mk.injEq] at hmul
  rw [← hmul]
  symm
  rw [← Finset.sum_coe_sort (clebschGordanRange n m)
    (fun k => ∑ l : Fin (k + 1), cgEntry n m k i j l * cgEntry n m k i' j' l)]
  refine Fintype.sum_equiv (componentLabelEquiv n m) _ _ ?_
  intro r
  refine Finset.sum_congr rfl fun l _ => ?_
  change cgMatrix n m (i, j) ⟨r, l⟩ * star (cgMatrix n m (i', j') ⟨r, l⟩) =
    cgEntry n m (componentDegree n m r) i j l * cgEntry n m (componentDegree n m r) i' j' l
  rw [cgMatrix_star, cgEntry_of_component, cgEntry_of_component]

theorem cgEntry_equivariant (n m k : ℕ) (U : SU2)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    (∑ l' : Fin (k + 1), cgEntry n m k i j l' * normalizedMatrix k U l' l) =
      ∑ i' : Fin (n + 1), ∑ j' : Fin (m + 1),
        normalizedMatrix n U i i' * normalizedMatrix m U j j' * cgEntry n m k i' j' l := by
  by_cases hk : triangleAdmissible n m k
  · rcases (mem_clebschGordanRange_iff n m k).mp
      ((triangleAdmissible_iff_mem_clebschGordanRange n m k).mp hk) with ⟨r, rfl⟩
    have heq := congrFun (congrFun (componentMatrix_equivariant n m r U) (i, j)) l
    have hmul := congrArg (normalizationFactor n m r * ·) heq
    simp only [Matrix.mul_apply, productMatrix, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Finset.mul_sum] at hmul
    have hlhs : (∑ l' : Fin (componentDegree n m r + 1),
          cgEntry n m (componentDegree n m r) i j l' *
            normalizedMatrix (componentDegree n m r) U l' l) =
        ∑ l' : Fin (componentDegree n m r + 1),
          normalizationFactor n m r *
            (componentMatrix n m r (i, j) l' *
              normalizedMatrix (componentDegree n m r) U l' l) := by
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [cgEntry_of_component, cgMatrix, mul_assoc]
    have hrhs : (∑ i' : Fin (n + 1), ∑ j' : Fin (m + 1),
          normalizedMatrix n U i i' * normalizedMatrix m U j j' *
            cgEntry n m (componentDegree n m r) i' j' l) =
        ∑ i' : Fin (n + 1), ∑ j' : Fin (m + 1),
          normalizationFactor n m r *
            (normalizedMatrix n U i i' * normalizedMatrix m U j j' *
              componentMatrix n m r (i', j') l) := by
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [cgEntry_of_component, cgMatrix]; ring
    rw [hlhs, hrhs, hmul]
  · simp [cgEntry_of_not_admissible hk]

def leftTriple (n₁ n₂ n₃ n₁₂ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) : ℂ :=
  ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l

def rightTriple (n₁ n₂ n₃ n₂₃ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) : ℂ :=
  ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n i₁ l₂₃ l

theorem leftTriple_conj (n₁ n₂ n₃ n₁₂ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    starRingEnd ℂ (leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l) =
      leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l := by
  unfold leftTriple
  rw [map_sum]
  refine Finset.sum_congr rfl fun l₁₂ _ => ?_
  rw [map_mul, cgEntry_conj, cgEntry_conj]

theorem rightTriple_conj (n₁ n₂ n₃ n₂₃ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    starRingEnd ℂ (rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l) =
      rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l := by
  unfold rightTriple
  rw [map_sum]
  refine Finset.sum_congr rfl fun l₂₃ _ => ?_
  rw [map_mul, cgEntry_conj, cgEntry_conj]

private theorem sum_swap3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {s : Finset δ} (f : α → β → γ → δ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d ∈ s, f a b c d) =
      ∑ d ∈ s, ∑ a : α, ∑ b : β, ∑ c : γ, f a b c d := by
  calc _ = ∑ a : α, ∑ b : β, ∑ d ∈ s, ∑ c : γ, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : α, ∑ d ∈ s, ∑ b : β, ∑ c : γ, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_swap4 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {s : Finset ε} (f : α → β → γ → δ → ε → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e ∈ s, f a b c d e) =
      ∑ e ∈ s, ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d e := by
  calc _ = ∑ a : α, ∑ e ∈ s, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d e :=
        Finset.sum_congr rfl fun a _ => sum_swap3 (f a)
    _ = _ := Finset.sum_comm

theorem leftTriple_orthogonality (n₁ n₂ n₃ n₁₂ n₁₂' n n' : ℕ)
    (l : Fin (n + 1)) (l' : Fin (n' + 1))
    (h1 : triangleAdmissible n₁ n₂ n₁₂) (h2 : triangleAdmissible n₁₂ n₃ n) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l * leftTriple n₁ n₂ n₃ n₁₂' n' i₁ i₂ i₃ l') =
      if n₁₂ = n₁₂' ∧ n = n' ∧ l.val = l'.val then 1 else 0 := by
  unfold leftTriple
  have hre : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      (∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l) *
      (∑ l₁₂' : Fin (n₁₂' + 1), cgEntry n₁ n₂ n₁₂' i₁ i₂ l₁₂' * cgEntry n₁₂' n₃ n' l₁₂' i₃ l')) =
      ∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂' + 1), ∑ i₃ : Fin (n₃ + 1),
        (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1),
          cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂' i₁ i₂ l₁₂') *
        (cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂' n₃ n' l₁₂' i₃ l') := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun l₁₂ _ => ?_
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun l₁₂' _ => ?_
    calc (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l *
            (cgEntry n₁ n₂ n₁₂' i₁ i₂ l₁₂' * cgEntry n₁₂' n₃ n' l₁₂' i₃ l'))
        = ∑ i₃ : Fin (n₃ + 1), ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1),
            cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l *
              (cgEntry n₁ n₂ n₁₂' i₁ i₂ l₁₂' * cgEntry n₁₂' n₃ n' l₁₂' i₃ l') := by
          calc _ = ∑ i₁ : Fin (n₁ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₂ : Fin (n₂ + 1), _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => by ring
  rw [hre]
  simp_rw [cgEntry_orthogonality n₁ n₂ n₁₂ n₁₂' _ _ h1]
  by_cases hn12 : n₁₂ = n₁₂'
  · subst hn12
    simp only [true_and]
    have hcollapse : (∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        (if l₁₂.val = l₁₂'.val then (1 : ℂ) else 0) *
          (cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n' l₁₂' i₃ l')) =
        ∑ l₁₂ : Fin (n₁₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n' l₁₂ i₃ l' := by
      refine Finset.sum_congr rfl fun l₁₂ _ => ?_
      rw [Finset.sum_eq_single l₁₂]
      · simp
      · intro l₁₂' _ hne
        have hvn : l₁₂.val ≠ l₁₂'.val := fun h => hne (Fin.ext h.symm)
        simp [hvn]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcollapse, cgEntry_orthogonality n₁₂ n₃ n n' l l' h2]
  · simp only [hn12, false_and, ite_false, zero_mul, Finset.sum_const_zero]

theorem rightTriple_orthogonality (n₁ n₂ n₃ n₂₃ n₂₃' n n' : ℕ)
    (l : Fin (n + 1)) (l' : Fin (n' + 1))
    (h1 : triangleAdmissible n₂ n₃ n₂₃) (h2 : triangleAdmissible n₁ n₂₃ n) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l * rightTriple n₁ n₂ n₃ n₂₃' n' i₁ i₂ i₃ l') =
      if n₂₃ = n₂₃' ∧ n = n' ∧ l.val = l'.val then 1 else 0 := by
  unfold rightTriple
  have hre : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n i₁ l₂₃ l) *
      (∑ l₂₃' : Fin (n₂₃' + 1), cgEntry n₂ n₃ n₂₃' i₂ i₃ l₂₃' * cgEntry n₁ n₂₃' n' i₁ l₂₃' l')) =
      ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃' + 1), ∑ i₁ : Fin (n₁ + 1),
        (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃' i₂ i₃ l₂₃') *
        (cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃' n' i₁ l₂₃' l') := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun l₂₃ _ => ?_
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun l₂₃' _ => Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by ring
  rw [hre]
  simp_rw [cgEntry_orthogonality n₂ n₃ n₂₃ n₂₃' _ _ h1]
  by_cases hn23 : n₂₃ = n₂₃'
  · subst hn23
    simp only [true_and]
    have hcollapse : (∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃ + 1), ∑ i₁ : Fin (n₁ + 1),
        (if l₂₃.val = l₂₃'.val then (1 : ℂ) else 0) *
          (cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n' i₁ l₂₃' l')) =
        ∑ i₁ : Fin (n₁ + 1), ∑ l₂₃ : Fin (n₂₃ + 1),
          cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n' i₁ l₂₃ l' := by
      trans (∑ l₂₃ : Fin (n₂₃ + 1), ∑ i₁ : Fin (n₁ + 1),
          cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n' i₁ l₂₃ l')
      · refine Finset.sum_congr rfl fun l₂₃ _ => ?_
        rw [Finset.sum_eq_single l₂₃]
        · simp
        · intro l₂₃' _ hne
          have hvn : l₂₃.val ≠ l₂₃'.val := fun h => hne (Fin.ext h.symm)
          simp [hvn]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact Finset.sum_comm
    rw [hcollapse, cgEntry_orthogonality n₁ n₂₃ n n' l l' h2]
  · simp only [hn23, false_and, ite_false, zero_mul, Finset.sum_const_zero]

theorem rightTriple_completeness (n₁ n₂ n₃ : ℕ)
    (i₁ i₁' : Fin (n₁ + 1)) (i₂ i₂' : Fin (n₂ + 1)) (i₃ i₃' : Fin (n₃ + 1)) :
    (∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
      rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l * rightTriple n₁ n₂ n₃ n₂₃ n i₁' i₂' i₃' l) =
      if i₁ = i₁' ∧ i₂ = i₂' ∧ i₃ = i₃' then 1 else 0 := by
  unfold rightTriple
  have hinner : ∀ n₂₃ ∈ clebschGordanRange n₂ n₃,
      (∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
        (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n i₁ l₂₃ l) *
        (∑ l₂₃' : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃' * cgEntry n₁ n₂₃ n i₁' l₂₃' l)) =
      (if i₁ = i₁' then (1 : ℂ) else 0) *
        ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃ := by
    intro n₂₃ _
    have hre : (∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
        (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n i₁ l₂₃ l) *
        (∑ l₂₃' : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃' * cgEntry n₁ n₂₃ n i₁' l₂₃' l)) =
        ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃ + 1),
          (cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃') *
          (∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
            cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n i₁' l₂₃' l) := by
      calc _ = ∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
            ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃ + 1),
              cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃' *
                (cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n i₁' l₂₃' l) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_congr rfl fun l₂₃' _ => by ring
        _ = ∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃ + 1),
              ∑ l : Fin (n + 1),
                cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃' *
                  (cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n i₁' l₂₃' l) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_comm
        _ = ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₂₃' : Fin (n₂₃ + 1),
              ∑ n ∈ clebschGordanRange n₁ n₂₃, ∑ l : Fin (n + 1),
                cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₂ n₃ n₂₃ i₂' i₃' l₂₃' *
                  (cgEntry n₁ n₂₃ n i₁ l₂₃ l * cgEntry n₁ n₂₃ n i₁' l₂₃' l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_congr rfl fun l₂₃' _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    rw [hre]
    simp_rw [cgEntry_completeness n₁ n₂₃ i₁ i₁']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂₃ _ => ?_
    rw [Finset.sum_eq_single l₂₃]
    · by_cases hi1 : i₁ = i₁' <;> simp [hi1]
    · intro l₂₃' _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, cgEntry_completeness n₂ n₃ i₂ i₂' i₃ i₃']
  by_cases hi1 : i₁ = i₁' <;> by_cases hi23 : i₂ = i₂' ∧ i₃ = i₃' <;> simp [hi1, hi23]

theorem leftTriple_equivariant (n₁ n₂ n₃ n₁₂ n : ℕ) (U : SU2)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    (∑ l' : Fin (n + 1), leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l' * normalizedMatrix n U l' l) =
      ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
        normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ * normalizedMatrix n₃ U i₃ j₃ *
          leftTriple n₁ n₂ n₃ n₁₂ n j₁ j₂ j₃ l := by
  unfold leftTriple
  calc (∑ l' : Fin (n + 1),
        (∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l') *
          normalizedMatrix n U l' l)
      = ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ *
          (∑ l' : Fin (n + 1), cgEntry n₁₂ n₃ n l₁₂ i₃ l' * normalizedMatrix n U l' l) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_congr rfl fun l' _ => by ring
    _ = ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ *
          (∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1),
            normalizedMatrix n₁₂ U l₁₂ k₁₂ * normalizedMatrix n₃ U i₃ j₃ *
              cgEntry n₁₂ n₃ n k₁₂ j₃ l) := by
        exact Finset.sum_congr rfl fun l₁₂ _ => by rw [cgEntry_equivariant]
    _ = ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          (∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * normalizedMatrix n₁₂ U l₁₂ k₁₂) *
            normalizedMatrix n₃ U i₃ j₃ * cgEntry n₁₂ n₃ n k₁₂ j₃ l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁₂ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun l₁₂ _ => by ring
    _ = ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          (∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1),
            normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
              cgEntry n₁ n₂ n₁₂ j₁ j₂ k₁₂) *
            normalizedMatrix n₃ U i₃ j₃ * cgEntry n₁₂ n₃ n k₁₂ j₃ l := by
        exact Finset.sum_congr rfl fun k₁₂ _ => Finset.sum_congr rfl fun j₃ _ => by
          rw [cgEntry_equivariant]
    _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc (∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1), ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1),
              normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
                cgEntry n₁ n₂ n₁₂ j₁ j₂ k₁₂ * normalizedMatrix n₃ U i₃ j₃ *
                cgEntry n₁₂ n₃ n k₁₂ j₃ l)
            = ∑ j₁ : Fin (n₁ + 1), ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1),
                ∑ j₂ : Fin (n₂ + 1),
                  normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
                    cgEntry n₁ n₂ n₁₂ j₁ j₂ k₁₂ * normalizedMatrix n₃ U i₃ j₃ *
                    cgEntry n₁₂ n₃ n k₁₂ j₃ l := by
              calc _ = ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₁ : Fin (n₁ + 1), ∑ j₃ : Fin (n₃ + 1),
                    ∑ j₂ : Fin (n₂ + 1), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
          _ = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
                ∑ k₁₂ : Fin (n₁₂ + 1),
                  normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
                    cgEntry n₁ n₂ n₁₂ j₁ j₂ k₁₂ * normalizedMatrix n₃ U i₃ j₃ *
                    cgEntry n₁₂ n₃ n k₁₂ j₃ l := by
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              calc _ = ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ j₂ : Fin (n₂ + 1), ∑ k₁₂ : Fin (n₁₂ + 1), ∑ j₃ : Fin (n₃ + 1), _ :=
                    Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
              Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun k₁₂ _ => by ring

theorem rightTriple_equivariant (n₁ n₂ n₃ n₂₃ n : ℕ) (U : SU2)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    (∑ l' : Fin (n + 1), rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l' * normalizedMatrix n U l' l) =
      ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
        normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ * normalizedMatrix n₃ U i₃ j₃ *
          rightTriple n₁ n₂ n₃ n₂₃ n j₁ j₂ j₃ l := by
  unfold rightTriple
  calc (∑ l' : Fin (n + 1),
        (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n i₁ l₂₃ l') *
          normalizedMatrix n U l' l)
      = ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
          (∑ l' : Fin (n + 1), cgEntry n₁ n₂₃ n i₁ l₂₃ l' * normalizedMatrix n U l' l) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_congr rfl fun l' _ => by ring
    _ = ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
          (∑ j₁ : Fin (n₁ + 1), ∑ k₂₃ : Fin (n₂₃ + 1),
            normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂₃ U l₂₃ k₂₃ *
              cgEntry n₁ n₂₃ n j₁ k₂₃ l) := by
        exact Finset.sum_congr rfl fun l₂₃ _ => by rw [cgEntry_equivariant]
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ k₂₃ : Fin (n₂₃ + 1),
          normalizedMatrix n₁ U i₁ j₁ *
            (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * normalizedMatrix n₂₃ U l₂₃ k₂₃) *
            cgEntry n₁ n₂₃ n j₁ k₂₃ l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k₂₃ _ => Finset.sum_congr rfl fun l₂₃ _ => by ring
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ k₂₃ : Fin (n₂₃ + 1),
          normalizedMatrix n₁ U i₁ j₁ *
            (∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
              normalizedMatrix n₂ U i₂ j₂ * normalizedMatrix n₃ U i₃ j₃ *
                cgEntry n₂ n₃ n₂₃ j₂ j₃ k₂₃) *
            cgEntry n₁ n₂₃ n j₁ k₂₃ l := by
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k₂₃ _ => by
          rw [cgEntry_equivariant]
    _ = _ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        calc (∑ k₂₃ : Fin (n₂₃ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
              normalizedMatrix n₁ U i₁ j₁ *
                (normalizedMatrix n₂ U i₂ j₂ * normalizedMatrix n₃ U i₃ j₃ *
                  cgEntry n₂ n₃ n₂₃ j₂ j₃ k₂₃) *
                cgEntry n₁ n₂₃ n j₁ k₂₃ l)
            = ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1), ∑ k₂₃ : Fin (n₂₃ + 1),
                normalizedMatrix n₁ U i₁ j₁ *
                  (normalizedMatrix n₂ U i₂ j₂ * normalizedMatrix n₃ U i₃ j₃ *
                    cgEntry n₂ n₃ n₂₃ j₂ j₃ k₂₃) *
                  cgEntry n₁ n₂₃ n j₁ k₂₃ l := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ =>
              Finset.sum_congr rfl fun k₂₃ _ => by ring

def recouplingBlock (n₁ n₂ n₃ n₁₂ n₂₃ nL nR : ℕ) :
    Matrix (Fin (nL + 1)) (Fin (nR + 1)) ℂ :=
  fun lL lR =>
    ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL * rightTriple n₁ n₂ n₃ n₂₃ nR i₁ i₂ i₃ lR

private theorem normalizedMatrix_conjTranspose_mul (n : ℕ) (U : SU2) :
    (normalizedMatrix n U).conjTranspose * normalizedMatrix n U = 1 :=
  mul_eq_one_comm.mp (normalizedMatrix_mul_conjTranspose n U)

private theorem leftTriple_adjoint_equivariant (n₁ n₂ n₃ n₁₂ nL : ℕ) (U : SU2)
    (j₁ : Fin (n₁ + 1)) (j₂ : Fin (n₂ + 1)) (j₃ : Fin (n₃ + 1)) (lL : Fin (nL + 1)) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL *
        (normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
          normalizedMatrix n₃ U i₃ j₃)) =
      ∑ kL : Fin (nL + 1), normalizedMatrix nL U lL kL *
        leftTriple n₁ n₂ n₃ n₁₂ nL j₁ j₂ j₃ kL := by
  have hinv := leftTriple_equivariant n₁ n₂ n₃ n₁₂ nL U⁻¹ j₁ j₂ j₃ lL
  have hUinv : ∀ (n : ℕ) (a b : Fin (n + 1)),
      normalizedMatrix n U⁻¹ a b = star (normalizedMatrix n U b a) := by
    intro n a b
    have h1 : normalizedMatrix n U⁻¹ = (normalizedMatrix n U).conjTranspose := by
      have hm := normalizedMatrix_mul n U U⁻¹
      rw [mul_inv_cancel, normalizedMatrix_one] at hm
      have hl := congrArg ((normalizedMatrix n U).conjTranspose * ·) hm
      rw [← Matrix.mul_assoc, normalizedMatrix_conjTranspose_mul,
          Matrix.one_mul, Matrix.mul_one] at hl
      exact hl.symm
    rw [h1, Matrix.conjTranspose_apply]
  have hconj := congrArg (starRingEnd ℂ) hinv
  simp only [map_sum, map_mul, leftTriple_conj] at hconj
  have hstarU : ∀ (n : ℕ) (a b : Fin (n + 1)),
      starRingEnd ℂ (normalizedMatrix n U⁻¹ a b) = normalizedMatrix n U b a := by
    intro n a b
    rw [hUinv n a b]
    exact star_star _
  simp only [hstarU] at hconj
  calc _ = ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
          normalizedMatrix n₃ U i₃ j₃ * leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL := by
        exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun i₃ _ => by ring
    _ = ∑ kL : Fin (nL + 1),
        leftTriple n₁ n₂ n₃ n₁₂ nL j₁ j₂ j₃ kL * normalizedMatrix nL U lL kL := hconj.symm
    _ = _ := Finset.sum_congr rfl fun kL _ => mul_comm _ _

theorem recouplingBlock_equivariant (n₁ n₂ n₃ n₁₂ n₂₃ nL nR : ℕ) (U : SU2) :
    recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR * normalizedMatrix nR U =
      normalizedMatrix nL U * recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR := by
  ext lL lR
  simp only [Matrix.mul_apply, recouplingBlock]
  calc (∑ kR : Fin (nR + 1),
        (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL * rightTriple n₁ n₂ n₃ n₂₃ nR i₁ i₂ i₃ kR) *
          normalizedMatrix nR U kR lR)
      = ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL *
            (∑ kR : Fin (nR + 1),
              rightTriple n₁ n₂ n₃ n₂₃ nR i₁ i₂ i₃ kR * normalizedMatrix nR U kR lR) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun kR _ => by ring
    _ = ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL *
            (∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
              normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
                normalizedMatrix n₃ U i₃ j₃ * rightTriple n₁ n₂ n₃ n₂₃ nR j₁ j₂ j₃ lR) := by
        exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun i₃ _ => by rw [rightTriple_equivariant]
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL *
              (normalizedMatrix n₁ U i₁ j₁ * normalizedMatrix n₂ U i₂ j₂ *
                normalizedMatrix n₃ U i₃ j₃)) *
            rightTriple n₁ n₂ n₃ n₂₃ nR j₁ j₂ j₃ lR := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by ring
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          (∑ kL : Fin (nL + 1), normalizedMatrix nL U lL kL *
            leftTriple n₁ n₂ n₃ n₁₂ nL j₁ j₂ j₃ kL) *
            rightTriple n₁ n₂ n₃ n₂₃ nR j₁ j₂ j₃ lR := by
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => by rw [leftTriple_adjoint_equivariant]
    _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun kL _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => by ring

def recouplingIntertwiner (n₁ n₂ n₃ n₁₂ n₂₃ nL nR : ℕ) :
    Representation.IntertwiningMap (normalizedRepresentation nR) (normalizedRepresentation nL) :=
  { Matrix.toLin' (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR) with
    isIntertwining' U := by
      apply LinearMap.ext
      intro v
      change (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR).mulVec (normalizedAction nR U v) =
        normalizedAction nL U ((recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR).mulVec v)
      simp only [normalizedAction_matrix, Matrix.mulVec_mulVec, recouplingBlock_equivariant] }

theorem recouplingBlock_eq_zero_of_ne (n₁ n₂ n₃ n₁₂ n₂₃ nL nR : ℕ) (hne : nL ≠ nR) :
    recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR = 0 := by
  let _ := normalizedRepresentation_irreducible nL
  let _ := normalizedRepresentation_irreducible nR
  rcases Representation.IsIrreducible.bijective_or_eq_zero
      (recouplingIntertwiner n₁ n₂ n₃ n₁₂ n₂₃ nL nR) with h | h
  · have he :=
      (LinearEquiv.ofBijective
        (recouplingIntertwiner n₁ n₂ n₃ n₁₂ n₂₃ nL nR).toLinearMap h).finrank_eq
    simp only [Vec, Module.finrank_pi, Fintype.card_fin] at he
    exact (hne (Nat.add_right_cancel he).symm).elim
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have he := congrArg (fun f => f.toLinearMap v) h
    change (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR).mulVec v = 0 at he
    change (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR).mulVec v = (0 : Matrix _ _ ℂ).mulVec v
    rw [Matrix.zero_mulVec]
    exact he

theorem recouplingBlock_conj (n₁ n₂ n₃ n₁₂ n₂₃ nL nR : ℕ)
    (lL : Fin (nL + 1)) (lR : Fin (nR + 1)) :
    starRingEnd ℂ (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR lL lR) =
      recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL nR lL lR := by
  unfold recouplingBlock
  simp only [map_sum, map_mul, leftTriple_conj, rightTriple_conj]

def recouplingCoeff (n₁ n₂ n₃ n n₁₂ n₂₃ : SpinLabel) : ℝ :=
  (recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n n ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩).re

theorem ofReal_recouplingCoeff (n₁ n₂ n₃ n n₁₂ n₂₃ : SpinLabel) :
    (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) =
      recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n n ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ := by
  unfold recouplingCoeff
  exact Complex.conj_eq_iff_re.mp (recouplingBlock_conj n₁ n₂ n₃ n₁₂ n₂₃ n n _ _)

theorem recouplingBlock_eq_scalar (n₁ n₂ n₃ n₁₂ n₂₃ n : ℕ) :
    recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n n =
      (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  let _ := normalizedRepresentation_irreducible n
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := normalizedRepresentation n)).2 (recouplingIntertwiner n₁ n₂ n₃ n₁₂ n₂₃ n n)
  have hmat : recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n n =
      c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have he := congrArg (fun f => f.toLinearMap v) hc
    simpa [Representation.IntertwiningMap.algebraMap_apply,
      Representation.IntertwiningMap.smul_apply, Matrix.mulVecLin_apply] using! he.symm
  have h0 := congrFun (congrFun hmat ⟨0, Nat.succ_pos n⟩) ⟨0, Nat.succ_pos n⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  rw [← ofReal_recouplingCoeff] at h0
  rw [← h0] at hmat
  exact hmat

theorem recouplingCoeff_eq_zero_of_not_tetAdmissible {n₁ n₂ n₃ n n₁₂ n₂₃ : SpinLabel}
    (h : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃) :
    recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_recouplingCoeff, Complex.ofReal_zero]
  unfold recouplingBlock leftTriple rightTriple
  by_cases h1 : triangleAdmissible n₁ n₂ n₁₂
  · by_cases h2 : triangleAdmissible n₁ n n₂₃
    · by_cases h3 : triangleAdmissible n₃ n₂ n₂₃
      · have h4 : ¬ triangleAdmissible n₃ n n₁₂ := fun hc => h ⟨h1, h2, h3, hc⟩
        have h4' : ¬ triangleAdmissible n₁₂ n₃ n := fun hc =>
          h4 (triangleAdmissible_rot hc)
        simp [cgEntry_of_not_admissible h4']
      · have h3' : ¬ triangleAdmissible n₂ n₃ n₂₃ := fun hc =>
          h3 (triangleAdmissible_perm12 hc)
        simp [cgEntry_of_not_admissible h3']
    · have h2' : ¬ triangleAdmissible n₁ n₂₃ n := fun hc =>
        h2 (triangleAdmissible_perm23 hc)
      simp [cgEntry_of_not_admissible h2']
  · simp [cgEntry_of_not_admissible h1]

theorem leftTriple_eq_sum_rightTriple (n₁ n₂ n₃ n₁₂ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
          rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l := by
  calc leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l
      = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          leftTriple n₁ n₂ n₃ n₁₂ n j₁ j₂ j₃ l *
            (if j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single i₃]
            · simp
            · intro j₃ _ h; simp [h]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j₂ _ h; simp [h]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j₁ _ h; simp [h]
        · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          leftTriple n₁ n₂ n₃ n₁₂ n j₁ j₂ j₃ l *
            (∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ nR ∈ clebschGordanRange n₁ n₂₃,
              ∑ lR : Fin (nR + 1),
                rightTriple n₁ n₂ n₃ n₂₃ nR j₁ j₂ j₃ lR *
                  rightTriple n₁ n₂ n₃ n₂₃ nR i₁ i₂ i₃ lR) := by
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => by rw [rightTriple_completeness]
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ nR ∈ clebschGordanRange n₁ n₂₃,
          ∑ lR : Fin (nR + 1),
            recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ n nR l lR *
              rightTriple n₁ n₂ n₃ n₂₃ nR i₁ i₂ i₃ lR := by
        unfold recouplingBlock
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun n₂₃ _ => ?_
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun nR _ => ?_
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun lR _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => by ring
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l := by
        refine Finset.sum_congr rfl fun n₂₃ _ => ?_
        by_cases hn : n ∈ clebschGordanRange n₁ n₂₃
        · rw [Finset.sum_eq_single n]
          · simp_rw [recouplingBlock_eq_scalar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            rw [Finset.sum_eq_single l]
            · simp
            · intro lR _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro nR _ hne
            apply Finset.sum_eq_zero; intro lR _
            rw [recouplingBlock_eq_zero_of_ne _ _ _ _ _ _ _ hne.symm]
            simp
          · intro h; exact (h hn).elim
        · have hnot : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := by
            intro ht
            apply hn
            exact (triangleAdmissible_iff_mem_clebschGordanRange n₁ n₂₃ n).mp
              (triangleAdmissible_perm23 ht.2.1)
          rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnot]
          simp only [Complex.ofReal_zero, zero_mul]
          apply Finset.sum_eq_zero; intro nR hnR
          have hne : n ≠ nR := fun h => hn (h ▸ hnR)
          apply Finset.sum_eq_zero; intro lR _
          rw [recouplingBlock_eq_zero_of_ne _ _ _ _ _ _ _ hne]
          simp

theorem recouplingCoeff_orthogonality_right (n₁ n₂ n₃ n n₁₂ n₁₂' : SpinLabel)
    (h1 : triangleAdmissible n₁ n₂ n₁₂) (h2 : triangleAdmissible n₁₂ n₃ n) :
    (∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
      recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ * recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃) =
      if n₁₂ = n₁₂' then 1 else 0 := by
  apply Complex.ofReal_injective
  push_cast
  rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hl := leftTriple_orthogonality n₁ n₂ n₃ n₁₂ n₁₂' n n ⟨0, Nat.succ_pos n⟩
    ⟨0, Nat.succ_pos n⟩ h1 h2
  simp only [and_true] at hl
  rw [← hl]
  symm
  calc (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩ *
          leftTriple n₁ n₂ n₃ n₁₂' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩)
      = ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          (∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
              rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) *
          (∑ n₂₃' ∈ clebschGordanRange n₂ n₃,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃' : ℂ) *
              rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) := by
        exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun i₃ _ => by
            rw [leftTriple_eq_sum_rightTriple, leftTriple_eq_sum_rightTriple]
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ n₂₃' ∈ clebschGordanRange n₂ n₃,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃' : ℂ) *
            (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
              rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩ *
                rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun n₂₃ _ => ?_
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun n₂₃' _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by ring
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃ : ℂ) := by
        refine Finset.sum_congr rfl fun n₂₃ hn₂₃ => ?_
        by_cases h123 : triangleAdmissible n₁ n₂₃ n
        · have h23 : triangleAdmissible n₂ n₃ n₂₃ :=
            (triangleAdmissible_iff_mem_clebschGordanRange n₂ n₃ n₂₃).mpr hn₂₃
          rw [Finset.sum_eq_single n₂₃]
          · rw [rightTriple_orthogonality n₁ n₂ n₃ n₂₃ n₂₃ n n _ _ h23 h123]
            simp
          · intro n₂₃' _ hne
            rw [rightTriple_orthogonality n₁ n₂ n₃ n₂₃ n₂₃' n n _ _ h23 h123]
            simp [hne.symm]
          · intro h; exact (h hn₂₃).elim
        · have hnot : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := fun ht =>
            h123 (triangleAdmissible_perm23 ht.2.1)
          rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnot]
          simp

theorem leftTriple_completeness (n₁ n₂ n₃ : ℕ)
    (i₁ i₁' : Fin (n₁ + 1)) (i₂ i₂' : Fin (n₂ + 1)) (i₃ i₃' : Fin (n₃ + 1)) :
    (∑ n₁₂ ∈ clebschGordanRange n₁ n₂, ∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
      leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l * leftTriple n₁ n₂ n₃ n₁₂ n i₁' i₂' i₃' l) =
      if i₁ = i₁' ∧ i₂ = i₂' ∧ i₃ = i₃' then 1 else 0 := by
  unfold leftTriple
  have hinner : ∀ n₁₂ ∈ clebschGordanRange n₁ n₂,
      (∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
        (∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l) *
        (∑ l₁₂' : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂' * cgEntry n₁₂ n₃ n l₁₂' i₃' l)) =
      (if i₃ = i₃' then (1 : ℂ) else 0) *
        ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂ := by
    intro n₁₂ _
    have hre : (∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
        (∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁₂ n₃ n l₁₂ i₃ l) *
        (∑ l₁₂' : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂' * cgEntry n₁₂ n₃ n l₁₂' i₃' l)) =
        ∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂ + 1),
          (cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂') *
          (∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
            cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n l₁₂' i₃' l) := by
      calc _ = ∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
            ∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂ + 1),
              cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂' *
                (cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n l₁₂' i₃' l) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_congr rfl fun l₁₂' _ => by ring
        _ = ∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂ + 1),
              ∑ l : Fin (n + 1),
                cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂' *
                  (cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n l₁₂' i₃' l) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_comm
        _ = ∑ l₁₂ : Fin (n₁₂ + 1), ∑ l₁₂' : Fin (n₁₂ + 1),
              ∑ n ∈ clebschGordanRange n₁₂ n₃, ∑ l : Fin (n + 1),
                cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ * cgEntry n₁ n₂ n₁₂ i₁' i₂' l₁₂' *
                  (cgEntry n₁₂ n₃ n l₁₂ i₃ l * cgEntry n₁₂ n₃ n l₁₂' i₃' l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_congr rfl fun l₁₂' _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    rw [hre]
    simp_rw [cgEntry_completeness n₁₂ n₃]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁₂ _ => ?_
    rw [Finset.sum_eq_single l₁₂]
    · by_cases hi3 : i₃ = i₃' <;> simp [hi3]
    · intro l₁₂' _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, cgEntry_completeness n₁ n₂ i₁ i₁' i₂ i₂']
  by_cases hi12 : i₁ = i₁' ∧ i₂ = i₂' <;> by_cases hi3 : i₃ = i₃' <;> simp [hi12, hi3]

theorem rightTriple_eq_sum_leftTriple (n₁ n₂ n₃ n₂₃ n : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (l : Fin (n + 1)) :
    rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l =
      ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
        (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
          leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l := by
  calc rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ l
      = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          rightTriple n₁ n₂ n₃ n₂₃ n j₁ j₂ j₃ l *
            (if j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single i₃]
            · simp
            · intro j₃ _ h; simp [h]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j₂ _ h; simp [h]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j₁ _ h; simp [h]
        · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ j₁ : Fin (n₁ + 1), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₃ + 1),
          rightTriple n₁ n₂ n₃ n₂₃ n j₁ j₂ j₃ l *
            (∑ n₁₂ ∈ clebschGordanRange n₁ n₂, ∑ nL ∈ clebschGordanRange n₁₂ n₃,
              ∑ lL : Fin (nL + 1),
                leftTriple n₁ n₂ n₃ n₁₂ nL j₁ j₂ j₃ lL *
                  leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL) := by
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => by rw [leftTriple_completeness]
    _ = ∑ n₁₂ ∈ clebschGordanRange n₁ n₂, ∑ nL ∈ clebschGordanRange n₁₂ n₃,
          ∑ lL : Fin (nL + 1),
            recouplingBlock n₁ n₂ n₃ n₁₂ n₂₃ nL n lL l *
              leftTriple n₁ n₂ n₃ n₁₂ nL i₁ i₂ i₃ lL := by
        unfold recouplingBlock
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun n₁₂ _ => ?_
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun nL _ => ?_
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun lL _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => by ring
    _ = ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ l := by
        refine Finset.sum_congr rfl fun n₁₂ _ => ?_
        by_cases hn : n ∈ clebschGordanRange n₁₂ n₃
        · rw [Finset.sum_eq_single n]
          · simp_rw [recouplingBlock_eq_scalar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            rw [Finset.sum_eq_single l]
            · simp
            · intro lL _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro nL _ hne
            apply Finset.sum_eq_zero; intro lL _
            rw [recouplingBlock_eq_zero_of_ne _ _ _ _ _ _ _ hne]
            simp
          · intro h; exact (h hn).elim
        · have hnot : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := by
            intro ht
            apply hn
            exact (triangleAdmissible_iff_mem_clebschGordanRange n₁₂ n₃ n).mp
              (triangleAdmissible_rot (triangleAdmissible_rot ht.2.2.2))
          rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnot]
          simp only [Complex.ofReal_zero, zero_mul]
          apply Finset.sum_eq_zero; intro nL hnL
          have hne : nL ≠ n := fun h => hn (h ▸ hnL)
          apply Finset.sum_eq_zero; intro lL _
          rw [recouplingBlock_eq_zero_of_ne _ _ _ _ _ _ _ hne]
          simp

theorem recouplingCoeff_orthogonality_left (n₁ n₂ n₃ n n₂₃ n₂₃' : SpinLabel)
    (h1 : triangleAdmissible n₂ n₃ n₂₃) (h2 : triangleAdmissible n₁ n₂₃ n) :
    (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
      recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ * recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃') =
      if n₂₃ = n₂₃' then 1 else 0 := by
  apply Complex.ofReal_injective
  push_cast
  rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hr := rightTriple_orthogonality n₁ n₂ n₃ n₂₃ n₂₃' n n ⟨0, Nat.succ_pos n⟩
    ⟨0, Nat.succ_pos n⟩ h1 h2
  simp only [and_true] at hr
  rw [← hr]
  symm
  calc (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        rightTriple n₁ n₂ n₃ n₂₃ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩ *
          rightTriple n₁ n₂ n₃ n₂₃' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩)
      = ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          (∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
              leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) *
          (∑ n₁₂' ∈ clebschGordanRange n₁ n₂,
            (recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃' : ℂ) *
              leftTriple n₁ n₂ n₃ n₁₂' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) := by
        exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun i₃ _ => by
            rw [rightTriple_eq_sum_leftTriple, rightTriple_eq_sum_leftTriple]
    _ = ∑ n₁₂ ∈ clebschGordanRange n₁ n₂, ∑ n₁₂' ∈ clebschGordanRange n₁ n₂,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂ n₃ n n₁₂' n₂₃' : ℂ) *
            (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
              leftTriple n₁ n₂ n₃ n₁₂ n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩ *
                leftTriple n₁ n₂ n₃ n₁₂' n i₁ i₂ i₃ ⟨0, Nat.succ_pos n⟩) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun n₁₂ _ => ?_
        rw [sum_swap3]
        exact Finset.sum_congr rfl fun n₁₂' _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by ring
    _ = ∑ n₁₂ ∈ clebschGordanRange n₁ n₂,
          (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃' : ℂ) := by
        refine Finset.sum_congr rfl fun n₁₂ hn₁₂ => ?_
        by_cases h123 : triangleAdmissible n₁₂ n₃ n
        · have h12 : triangleAdmissible n₁ n₂ n₁₂ :=
            (triangleAdmissible_iff_mem_clebschGordanRange n₁ n₂ n₁₂).mpr hn₁₂
          rw [Finset.sum_eq_single n₁₂]
          · rw [leftTriple_orthogonality n₁ n₂ n₃ n₁₂ n₁₂ n n _ _ h12 h123]
            simp
          · intro n₁₂' _ hne
            rw [leftTriple_orthogonality n₁ n₂ n₃ n₁₂ n₁₂' n n _ _ h12 h123]
            simp [hne.symm]
          · intro h; exact (h hn₁₂).elim
        · have hnot : ¬ tetAdmissible n₁ n₂ n₁₂ n₃ n n₂₃ := fun ht =>
            h123 (triangleAdmissible_rot (triangleAdmissible_rot ht.2.2.2))
          rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnot]
          simp

def quadA (n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (i₄ : Fin (n₄ + 1))
    (l : Fin (N + 1)) : ℂ :=
  ∑ l₁₂₃ : Fin (n₁₂₃ + 1),
    leftTriple n₁ n₂ n₃ n₁₂ n₁₂₃ i₁ i₂ i₃ l₁₂₃ * cgEntry n₁₂₃ n₄ N l₁₂₃ i₄ l

def quadC (n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (i₄ : Fin (n₄ + 1))
    (l : Fin (N + 1)) : ℂ :=
  ∑ l₂₃₄ : Fin (n₂₃₄ + 1),
    rightTriple n₂ n₃ n₄ n₃₄ n₂₃₄ i₂ i₃ i₄ l₂₃₄ * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l

theorem quadC_orthogonality (n₁ n₂ n₃ n₄ n₃₄ n₃₄' n₂₃₄ n₂₃₄' N : ℕ) (l : Fin (N + 1))
    (h1 : triangleAdmissible n₃ n₄ n₃₄) (h2 : triangleAdmissible n₂ n₃₄ n₂₃₄)
    (h3 : triangleAdmissible n₁ n₂₃₄ N) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
      quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l *
        quadC n₁ n₂ n₃ n₄ n₃₄' n₂₃₄' N i₁ i₂ i₃ i₄ l) =
      if n₃₄ = n₃₄' ∧ n₂₃₄ = n₂₃₄' then 1 else 0 := by
  unfold quadC
  have hre : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
      (∑ l₂₃₄ : Fin (n₂₃₄ + 1),
        rightTriple n₂ n₃ n₄ n₃₄ n₂₃₄ i₂ i₃ i₄ l₂₃₄ * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l) *
      (∑ l₂₃₄' : Fin (n₂₃₄' + 1),
        rightTriple n₂ n₃ n₄ n₃₄' n₂₃₄' i₂ i₃ i₄ l₂₃₄' * cgEntry n₁ n₂₃₄' N i₁ l₂₃₄' l)) =
      ∑ l₂₃₄ : Fin (n₂₃₄ + 1), ∑ l₂₃₄' : Fin (n₂₃₄' + 1), ∑ i₁ : Fin (n₁ + 1),
        (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
          rightTriple n₂ n₃ n₄ n₃₄ n₂₃₄ i₂ i₃ i₄ l₂₃₄ *
            rightTriple n₂ n₃ n₄ n₃₄' n₂₃₄' i₂ i₃ i₄ l₂₃₄') *
        (cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l * cgEntry n₁ n₂₃₄' N i₁ l₂₃₄' l) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap4]
    refine Finset.sum_congr rfl fun l₂₃₄ _ => ?_
    rw [sum_swap4]
    exact Finset.sum_congr rfl fun l₂₃₄' _ => Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ =>
        Finset.sum_congr rfl fun i₄ _ => by ring
  rw [hre]
  simp_rw [rightTriple_orthogonality n₂ n₃ n₄ n₃₄ n₃₄' n₂₃₄ n₂₃₄' _ _ h1 h2]
  by_cases hc : n₃₄ = n₃₄' ∧ n₂₃₄ = n₂₃₄'
  · rcases hc with ⟨rfl, rfl⟩
    simp only [true_and, ite_true]
    have hcol : (∑ l₂₃₄ : Fin (n₂₃₄ + 1), ∑ l₂₃₄' : Fin (n₂₃₄ + 1), ∑ i₁ : Fin (n₁ + 1),
        (if l₂₃₄.val = l₂₃₄'.val then (1 : ℂ) else 0) *
          (cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄' l)) =
        ∑ i₁ : Fin (n₁ + 1), ∑ l₂₃₄ : Fin (n₂₃₄ + 1),
          cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l := by
      trans (∑ l₂₃₄ : Fin (n₂₃₄ + 1), ∑ i₁ : Fin (n₁ + 1),
          cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l)
      · refine Finset.sum_congr rfl fun l₂₃₄ _ => ?_
        rw [Finset.sum_eq_single l₂₃₄]
        · simp
        · intro l₂₃₄' _ hne
          have hvn : l₂₃₄.val ≠ l₂₃₄'.val := fun h => hne (Fin.ext h.symm)
          simp [hvn]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact Finset.sum_comm
    rw [hcol, cgEntry_orthogonality n₁ n₂₃₄ N N l l h3]
    simp
  · simp only [hc, ite_false]
    apply Finset.sum_eq_zero; intro l₂₃₄ _
    apply Finset.sum_eq_zero; intro l₂₃₄' _
    apply Finset.sum_eq_zero; intro i₁ _
    have hne : ¬ (n₃₄ = n₃₄' ∧ n₂₃₄ = n₂₃₄' ∧ l₂₃₄.val = l₂₃₄'.val) := fun h =>
      hc ⟨h.1, h.2.1⟩
    simp [hne]

theorem quadA_expand_two_step (n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (i₄ : Fin (n₄ + 1))
    (l : Fin (N + 1)) :
    quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l =
      ∑ n₃₄ ∈ clebschGordanRange n₃ n₄, ∑ n₂₃₄ ∈ clebschGordanRange n₂ n₃₄,
        (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ : ℂ) *
          (recouplingCoeff n₁ n₂ n₃₄ N n₁₂ n₂₃₄ : ℂ) *
          quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l := by
  calc quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l
      = ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ *
          leftTriple n₁₂ n₃ n₄ n₁₂₃ N l₁₂ i₃ i₄ l := by
        unfold quadA leftTriple
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₁₂ _ => Finset.sum_congr rfl fun l₁₂₃ _ => by ring
    _ = ∑ l₁₂ : Fin (n₁₂ + 1), cgEntry n₁ n₂ n₁₂ i₁ i₂ l₁₂ *
          (∑ n₃₄ ∈ clebschGordanRange n₃ n₄,
            (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ : ℂ) *
              rightTriple n₁₂ n₃ n₄ n₃₄ N l₁₂ i₃ i₄ l) := by
        exact Finset.sum_congr rfl fun l₁₂ _ => by rw [leftTriple_eq_sum_rightTriple]
    _ = ∑ n₃₄ ∈ clebschGordanRange n₃ n₄,
          (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ : ℂ) *
            ∑ l₃₄ : Fin (n₃₄ + 1), cgEntry n₃ n₄ n₃₄ i₃ i₄ l₃₄ *
              leftTriple n₁ n₂ n₃₄ n₁₂ N i₁ i₂ l₃₄ l := by
        unfold rightTriple leftTriple
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₃₄ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₃₄ _ => Finset.sum_congr rfl fun l₁₂ _ => by ring
    _ = ∑ n₃₄ ∈ clebschGordanRange n₃ n₄,
          (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ : ℂ) *
            ∑ l₃₄ : Fin (n₃₄ + 1), cgEntry n₃ n₄ n₃₄ i₃ i₄ l₃₄ *
              (∑ n₂₃₄ ∈ clebschGordanRange n₂ n₃₄,
                (recouplingCoeff n₁ n₂ n₃₄ N n₁₂ n₂₃₄ : ℂ) *
                  rightTriple n₁ n₂ n₃₄ n₂₃₄ N i₁ i₂ l₃₄ l) := by
        exact Finset.sum_congr rfl fun n₃₄ _ => congrArg _ <|
          Finset.sum_congr rfl fun l₃₄ _ => by rw [leftTriple_eq_sum_rightTriple]
    _ = _ := by
        unfold quadC rightTriple
        refine Finset.sum_congr rfl fun n₃₄ _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂₃₄ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂₃₄ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l₃₄ _ => by ring

theorem quadA_expand_three_step (n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N : ℕ)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)) (i₄ : Fin (n₄ + 1))
    (l : Fin (N + 1)) :
    quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ n₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
        ∑ n₃₄ ∈ clebschGordanRange n₃ n₄,
          (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ : ℂ) *
            (recouplingCoeff n₂ n₃ n₄ n₂₃₄ n₂₃ n₃₄ : ℂ) *
            quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l := by
  calc quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l
      = ∑ l₁₂₃ : Fin (n₁₂₃ + 1),
          (∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
            (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
              rightTriple n₁ n₂ n₃ n₂₃ n₁₂₃ i₁ i₂ i₃ l₁₂₃) *
            cgEntry n₁₂₃ n₄ N l₁₂₃ i₄ l := by
        unfold quadA
        exact Finset.sum_congr rfl fun l₁₂₃ _ => by rw [leftTriple_eq_sum_rightTriple]
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
          (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
            ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
              leftTriple n₁ n₂₃ n₄ n₁₂₃ N i₁ l₂₃ i₄ l := by
        unfold rightTriple leftTriple
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂₃ _ => ?_
        have hswap : (∑ l₁₂₃ : Fin (n₁₂₃ + 1),
            (∑ l₂₃ : Fin (n₂₃ + 1),
              (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
                (cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ * cgEntry n₁ n₂₃ n₁₂₃ i₁ l₂₃ l₁₂₃)) *
              cgEntry n₁₂₃ n₄ N l₁₂₃ i₄ l) =
            ∑ l₂₃ : Fin (n₂₃ + 1), ∑ l₁₂₃ : Fin (n₁₂₃ + 1),
              (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
                (cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
                  (cgEntry n₁ n₂₃ n₁₂₃ i₁ l₂₃ l₁₂₃ * cgEntry n₁₂₃ n₄ N l₁₂₃ i₄ l)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l₂₃ _ => Finset.sum_congr rfl fun l₁₂₃ _ => by ring
        exact hswap
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
          (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
            ∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
              (∑ n₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
                (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ : ℂ) *
                  rightTriple n₁ n₂₃ n₄ n₂₃₄ N i₁ l₂₃ i₄ l) := by
        exact Finset.sum_congr rfl fun n₂₃ _ => congrArg _ <|
          Finset.sum_congr rfl fun l₂₃ _ => by rw [leftTriple_eq_sum_rightTriple]
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ n₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
          (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ : ℂ) *
            ∑ l₂₃₄ : Fin (n₂₃₄ + 1),
              leftTriple n₂ n₃ n₄ n₂₃ n₂₃₄ i₂ i₃ i₄ l₂₃₄ * cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l := by
        unfold rightTriple leftTriple
        refine Finset.sum_congr rfl fun n₂₃ _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂₃₄ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂₃₄ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l₂₃ _ => by ring
    _ = ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ n₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
          (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
            (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ : ℂ) *
            ∑ l₂₃₄ : Fin (n₂₃₄ + 1),
              (∑ n₃₄ ∈ clebschGordanRange n₃ n₄,
                (recouplingCoeff n₂ n₃ n₄ n₂₃₄ n₂₃ n₃₄ : ℂ) *
                  rightTriple n₂ n₃ n₄ n₃₄ n₂₃₄ i₂ i₃ i₄ l₂₃₄) *
                cgEntry n₁ n₂₃₄ N i₁ l₂₃₄ l := by
        exact Finset.sum_congr rfl fun n₂₃ _ => Finset.sum_congr rfl fun n₂₃₄ _ =>
          congrArg _ <| Finset.sum_congr rfl fun l₂₃₄ _ => by rw [leftTriple_eq_sum_rightTriple]
    _ = _ := by
        unfold quadC
        refine Finset.sum_congr rfl fun n₂₃ _ => Finset.sum_congr rfl fun n₂₃₄ _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n₃₄ _ => Finset.sum_congr rfl fun l₂₃₄ _ => by ring

theorem recouplingCoeff_pentagon (n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N : SpinLabel)
    (h1 : triangleAdmissible n₃ n₄ n₃₄) (h2 : triangleAdmissible n₂ n₃₄ n₂₃₄)
    (h3 : triangleAdmissible n₁ n₂₃₄ N) :
    recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ * recouplingCoeff n₁ n₂ n₃₄ N n₁₂ n₂₃₄ =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ *
          recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ *
          recouplingCoeff n₂ n₃ n₄ n₂₃₄ n₂₃ n₃₄ := by
  apply Complex.ofReal_injective
  push_cast
  let l0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  have htwo : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
      quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l0 *
        quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0) =
      (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ n₃₄ : ℂ) *
        (recouplingCoeff n₁ n₂ n₃₄ N n₁₂ n₂₃₄ : ℂ) := by
    simp_rw [quadA_expand_two_step]
    have hre : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
        (∑ m₃₄ ∈ clebschGordanRange n₃ n₄, ∑ m₂₃₄ ∈ clebschGordanRange n₂ m₃₄,
          (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ m₃₄ : ℂ) *
            (recouplingCoeff n₁ n₂ m₃₄ N n₁₂ m₂₃₄ : ℂ) *
            quadC n₁ n₂ n₃ n₄ m₃₄ m₂₃₄ N i₁ i₂ i₃ i₄ l0) *
          quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0) =
        ∑ m₃₄ ∈ clebschGordanRange n₃ n₄, ∑ m₂₃₄ ∈ clebschGordanRange n₂ m₃₄,
          (recouplingCoeff n₁₂ n₃ n₄ N n₁₂₃ m₃₄ : ℂ) *
            (recouplingCoeff n₁ n₂ m₃₄ N n₁₂ m₂₃₄ : ℂ) *
            (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
              quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0 *
                quadC n₁ n₂ n₃ n₄ m₃₄ m₂₃₄ N i₁ i₂ i₃ i₄ l0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [sum_swap4]
      refine Finset.sum_congr rfl fun m₃₄ _ => ?_
      rw [sum_swap4]
      exact Finset.sum_congr rfl fun m₂₃₄ _ => Finset.sum_congr rfl fun i₁ _ =>
        Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ =>
          Finset.sum_congr rfl fun i₄ _ => by ring
    rw [hre]
    simp_rw [quadC_orthogonality n₁ n₂ n₃ n₄ n₃₄ _ n₂₃₄ _ N l0 h1 h2 h3]
    have hmem1 : n₃₄ ∈ clebschGordanRange n₃ n₄ :=
      (triangleAdmissible_iff_mem_clebschGordanRange n₃ n₄ n₃₄).mp h1
    have hmem2 : n₂₃₄ ∈ clebschGordanRange n₂ n₃₄ :=
      (triangleAdmissible_iff_mem_clebschGordanRange n₂ n₃₄ n₂₃₄).mp h2
    rw [Finset.sum_eq_single n₃₄]
    · rw [Finset.sum_eq_single n₂₃₄]
      · simp
      · intro m₂₃₄ _ hne; simp [hne.symm]
      · intro h; exact (h hmem2).elim
    · intro m₃₄ _ hne
      apply Finset.sum_eq_zero; intro m₂₃₄ _
      simp [hne.symm]
    · intro h; exact (h hmem1).elim
  have hthree : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
      quadA n₁ n₂ n₃ n₄ n₁₂ n₁₂₃ N i₁ i₂ i₃ i₄ l0 *
        quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0) =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
          (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ n₂₃₄ : ℂ) *
          (recouplingCoeff n₂ n₃ n₄ n₂₃₄ n₂₃ n₃₄ : ℂ) := by
    simp_rw [quadA_expand_three_step]
    have hre : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
        (∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ m₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
          ∑ m₃₄ ∈ clebschGordanRange n₃ n₄,
            (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
              (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ m₂₃₄ : ℂ) *
              (recouplingCoeff n₂ n₃ n₄ m₂₃₄ n₂₃ m₃₄ : ℂ) *
              quadC n₁ n₂ n₃ n₄ m₃₄ m₂₃₄ N i₁ i₂ i₃ i₄ l0) *
          quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0) =
        ∑ n₂₃ ∈ clebschGordanRange n₂ n₃, ∑ m₂₃₄ ∈ clebschGordanRange n₂₃ n₄,
          ∑ m₃₄ ∈ clebschGordanRange n₃ n₄,
            (recouplingCoeff n₁ n₂ n₃ n₁₂₃ n₁₂ n₂₃ : ℂ) *
              (recouplingCoeff n₁ n₂₃ n₄ N n₁₂₃ m₂₃₄ : ℂ) *
              (recouplingCoeff n₂ n₃ n₄ m₂₃₄ n₂₃ m₃₄ : ℂ) *
              (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), ∑ i₄ : Fin (n₄ + 1),
                quadC n₁ n₂ n₃ n₄ n₃₄ n₂₃₄ N i₁ i₂ i₃ i₄ l0 *
                  quadC n₁ n₂ n₃ n₄ m₃₄ m₂₃₄ N i₁ i₂ i₃ i₄ l0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [sum_swap4]
      refine Finset.sum_congr rfl fun n₂₃ _ => ?_
      rw [sum_swap4]
      refine Finset.sum_congr rfl fun m₂₃₄ _ => ?_
      rw [sum_swap4]
      exact Finset.sum_congr rfl fun m₃₄ _ => Finset.sum_congr rfl fun i₁ _ =>
        Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ =>
          Finset.sum_congr rfl fun i₄ _ => by ring
    rw [hre]
    simp_rw [quadC_orthogonality n₁ n₂ n₃ n₄ n₃₄ _ n₂₃₄ _ N l0 h1 h2 h3]
    have hmem1 : n₃₄ ∈ clebschGordanRange n₃ n₄ :=
      (triangleAdmissible_iff_mem_clebschGordanRange n₃ n₄ n₃₄).mp h1
    refine Finset.sum_congr rfl fun n₂₃ _ => ?_
    by_cases hmem2 : n₂₃₄ ∈ clebschGordanRange n₂₃ n₄
    · rw [Finset.sum_eq_single n₂₃₄]
      · rw [Finset.sum_eq_single n₃₄]
        · simp
        · intro m₃₄ _ hne; simp [hne.symm]
        · intro h; exact (h hmem1).elim
      · intro m₂₃₄ _ hne
        apply Finset.sum_eq_zero; intro m₃₄ _
        simp [hne.symm]
      · intro h; exact (h hmem2).elim
    · have hnot : ¬ tetAdmissible n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := fun ht =>
        hmem2 ((triangleAdmissible_iff_mem_clebschGordanRange n₂₃ n₄ n₂₃₄).mp
          (triangleAdmissible_rot (triangleAdmissible_rot ht.2.2.2)))
      rw [recouplingCoeff_eq_zero_of_not_tetAdmissible hnot]
      simp only [Complex.ofReal_zero, mul_zero]
      apply Finset.sum_eq_zero; intro m₂₃₄ hm₂₃₄
      have hne : n₂₃₄ ≠ m₂₃₄ := fun h => hmem2 (h ▸ hm₂₃₄)
      apply Finset.sum_eq_zero; intro m₃₄ _
      simp [hne]
  exact htwo.symm.trans hthree

open Classical in
def recoupling6j (a b c d e f : SpinLabel) : ℝ :=
  if tetAdmissible a b c d e f then
    (-1 : ℝ) ^ ((a + b + d + e) / 2) * recouplingCoeff a b d e c f /
      Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1))
  else 0

theorem recoupling6j_eq_zero_of_not_tetAdmissible {a b c d e f : SpinLabel}
    (h : ¬ tetAdmissible a b c d e f) : recoupling6j a b c d e f = 0 := by
  unfold recoupling6j
  simp only [h, ite_false]

theorem recouplingCoeff_eq_recoupling6j (a b d e c f : SpinLabel) :
    recouplingCoeff a b d e c f =
      (-1 : ℝ) ^ ((a + b + d + e) / 2) *
        Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) * recoupling6j a b c d e f := by
  by_cases h : tetAdmissible a b c d e f
  · unfold recoupling6j
    simp only [h, ite_true]
    have hsq : Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpow : (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    field_simp
    calc recouplingCoeff a b d e c f
        = 1 * recouplingCoeff a b d e c f := (one_mul _).symm
      _ = (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) *
            recouplingCoeff a b d e c f := by rw [hpow]
      _ = _ := by ring
  · rw [recouplingCoeff_eq_zero_of_not_tetAdmissible h,
        recoupling6j_eq_zero_of_not_tetAdmissible h, mul_zero]

theorem recoupling6j_orthogonality_left (a b d e f f' : SpinLabel)
    (h1 : triangleAdmissible b d f) (h2 : triangleAdmissible a f e) :
    (∑ c ∈ clebschGordanRange a b,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c d e f') =
      if f = f' then 1 else 0 := by
  by_cases hf : f = f'
  · subst hf
    simp only [ite_true]
    have horth := recouplingCoeff_orthogonality_left a b d e f f h1 h2
    simp only [ite_true] at horth
    trans (∑ c ∈ clebschGordanRange a b,
      recouplingCoeff a b d e c f * recouplingCoeff a b d e c f)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [recouplingCoeff_eq_recoupling6j a b d e c f]
      have hpow : (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsq : Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) *
          Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) = ((c : ℝ) + 1) * ((f : ℝ) + 1) :=
        Real.mul_self_sqrt (by positivity)
      calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c d e f
          = (1 * (((c : ℝ) + 1) * ((f : ℝ) + 1))) *
              recoupling6j a b c d e f * recoupling6j a b c d e f := by ring
        _ = (((-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2)) *
              (Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) *
                Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)))) *
              recoupling6j a b c d e f * recoupling6j a b c d e f := by rw [hpow, hsq]
        _ = _ := by ring
    · exact horth
  · simp only [hf, ite_false]
    have horth := recouplingCoeff_orthogonality_left a b d e f f' h1 h2
    simp only [hf, ite_false] at horth
    have hsqf : Real.sqrt ((f : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqf' : Real.sqrt ((f' : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hscale : (∑ c ∈ clebschGordanRange a b,
        ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c d e f') =
        (Real.sqrt ((f : ℝ) + 1) / Real.sqrt ((f' : ℝ) + 1)) *
          ∑ c ∈ clebschGordanRange a b,
            recouplingCoeff a b d e c f * recouplingCoeff a b d e c f' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [recouplingCoeff_eq_recoupling6j a b d e c f,
          recouplingCoeff_eq_recoupling6j a b d e c f',
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1)]
      have hpow : (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsqc : Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1) = (c : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hsqf2 : Real.sqrt ((f : ℝ) + 1) * Real.sqrt ((f : ℝ) + 1) = (f : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      field_simp
      calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c d e f'
          = (1 * ((c : ℝ) + 1) * ((f : ℝ) + 1)) *
              recoupling6j a b c d e f * recoupling6j a b c d e f' := by ring
        _ = (((-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2)) *
              (Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1)) *
              (Real.sqrt ((f : ℝ) + 1) * Real.sqrt ((f : ℝ) + 1))) *
              recoupling6j a b c d e f * recoupling6j a b c d e f' := by rw [hpow, hsqc, hsqf2]
        _ = _ := by ring
    rw [hscale, horth, mul_zero]

theorem recoupling6j_orthogonality_right (a b d e c c' : SpinLabel)
    (h1 : triangleAdmissible a b c) (h2 : triangleAdmissible c d e) :
    (∑ f ∈ clebschGordanRange b d,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c' d e f) =
      if c = c' then 1 else 0 := by
  by_cases hc : c = c'
  · subst hc
    simp only [ite_true]
    have horth := recouplingCoeff_orthogonality_right a b d e c c h1 h2
    simp only [ite_true] at horth
    trans (∑ f ∈ clebschGordanRange b d,
      recouplingCoeff a b d e c f * recouplingCoeff a b d e c f)
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [recouplingCoeff_eq_recoupling6j a b d e c f]
      have hpow : (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsq : Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) *
          Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) = ((c : ℝ) + 1) * ((f : ℝ) + 1) :=
        Real.mul_self_sqrt (by positivity)
      calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c d e f
          = (1 * (((c : ℝ) + 1) * ((f : ℝ) + 1))) *
              recoupling6j a b c d e f * recoupling6j a b c d e f := by ring
        _ = (((-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2)) *
              (Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)) *
                Real.sqrt (((c : ℝ) + 1) * ((f : ℝ) + 1)))) *
              recoupling6j a b c d e f * recoupling6j a b c d e f := by rw [hpow, hsq]
        _ = _ := by ring
    · exact horth
  · simp only [hc, ite_false]
    have horth := recouplingCoeff_orthogonality_right a b d e c c' h1 h2
    simp only [hc, ite_false] at horth
    have hsqc : Real.sqrt ((c : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqc' : Real.sqrt ((c' : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hscale : (∑ f ∈ clebschGordanRange b d,
        ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c' d e f) =
        (Real.sqrt ((c : ℝ) + 1) / Real.sqrt ((c' : ℝ) + 1)) *
          ∑ f ∈ clebschGordanRange b d,
            recouplingCoeff a b d e c f * recouplingCoeff a b d e c' f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [recouplingCoeff_eq_recoupling6j a b d e c f,
          recouplingCoeff_eq_recoupling6j a b d e c' f,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (c' : ℝ) + 1)]
      have hpow : (-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsqc2 : Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1) = (c : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hsqf2 : Real.sqrt ((f : ℝ) + 1) * Real.sqrt ((f : ℝ) + 1) = (f : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      field_simp
      calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * recoupling6j a b c d e f * recoupling6j a b c' d e f
          = (1 * ((c : ℝ) + 1) * ((f : ℝ) + 1)) *
              recoupling6j a b c d e f * recoupling6j a b c' d e f := by ring
        _ = (((-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1 : ℝ) ^ ((a + b + d + e) / 2)) *
              (Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1)) *
              (Real.sqrt ((f : ℝ) + 1) * Real.sqrt ((f : ℝ) + 1))) *
              recoupling6j a b c d e f * recoupling6j a b c' d e f := by rw [hpow, hsqc2, hsqf2]
        _ = _ := by ring
    rw [hscale, horth, mul_zero]

private lemma neg_one_pow_eq_of_modEq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  conv_lhs => rw [ha]
  conv_rhs => rw [hb]
  rw [pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

theorem recoupling6j_biedenharn_elliott (n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N : SpinLabel)
    (h1 : triangleAdmissible n₃ n₄ n₃₄) (h2 : triangleAdmissible n₂ n₃₄ n₂₃₄)
    (h3 : triangleAdmissible n₁ n₂₃₄ N) :
    recoupling6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * recoupling6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄ =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) *
          ((n₂₃ : ℝ) + 1) *
          recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
          recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
          recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := by
  have hpent := recouplingCoeff_pentagon n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N h1 h2 h3
  rw [recouplingCoeff_eq_recoupling6j n₁₂ n₃ n₄ N n₁₂₃ n₃₄,
      recouplingCoeff_eq_recoupling6j n₁ n₂ n₃₄ N n₁₂ n₂₃₄] at hpent
  simp_rw [recouplingCoeff_eq_recoupling6j n₁ n₂ n₃ n₁₂₃ n₁₂,
      recouplingCoeff_eq_recoupling6j n₁ _ n₄ N n₁₂₃ n₂₃₄,
      recouplingCoeff_eq_recoupling6j n₂ n₃ n₄ n₂₃₄ _ n₃₄] at hpent
  let K : ℝ := Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1)) *
    Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1))
  have hK_pos : 0 < K := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hLsign : (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2) *
      (-1 : ℝ) ^ ((n₁ + n₂ + n₃₄ + N) / 2) =
      (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) := (pow_add _ _ _).symm
  have hLsign_sq : (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
      (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul_eq : K * (recoupling6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * recoupling6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄) =
      K * ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) *
          ((n₂₃ : ℝ) + 1) *
          recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
          recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
          recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := by
    have h1' :=
      congrArg (((-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2)) * ·) hpent
    have hlhs' : (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
        ((-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2) *
          Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1)) *
          recoupling6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ *
        ((-1 : ℝ) ^ ((n₁ + n₂ + n₃₄ + N) / 2) *
          Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1)) *
          recoupling6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄)) =
        K * (recoupling6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * recoupling6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄) := by
      calc _ = ((-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
            ((-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2) *
              (-1 : ℝ) ^ ((n₁ + n₂ + n₃₄ + N) / 2))) *
            K * (recoupling6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * recoupling6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄) := by
              dsimp [K]; ring
        _ = _ := by rw [hLsign, hLsign_sq, one_mul]
    rw [hlhs'] at h1'
    rw [h1', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂₃ _ => ?_
    by_cases hR : tetAdmissible n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ ∧
        tetAdmissible n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ ∧ tetAdmissible n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄
    · have hsq_prod : Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
          Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1)) *
          Real.sqrt (((n₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1)) = K * ((n₂₃ : ℝ) + 1) := by
        dsimp [K]
        repeat rw [Real.sqrt_mul (by positivity)]
        have hsq23 : Real.sqrt ((n₂₃ : ℝ) + 1) * Real.sqrt ((n₂₃ : ℝ) + 1) = (n₂₃ : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        calc Real.sqrt ((n₁₂ : ℝ) + 1) * Real.sqrt ((n₂₃ : ℝ) + 1) *
              (Real.sqrt ((n₁₂₃ : ℝ) + 1) * Real.sqrt ((n₂₃₄ : ℝ) + 1)) *
              (Real.sqrt ((n₂₃ : ℝ) + 1) * Real.sqrt ((n₃₄ : ℝ) + 1))
            = Real.sqrt ((n₁₂₃ : ℝ) + 1) * Real.sqrt ((n₃₄ : ℝ) + 1) *
              (Real.sqrt ((n₁₂ : ℝ) + 1) * Real.sqrt ((n₂₃₄ : ℝ) + 1)) *
              (Real.sqrt ((n₂₃ : ℝ) + 1) * Real.sqrt ((n₂₃ : ℝ) + 1)) := by ring
          _ = _ := by rw [hsq23]
      have hpar : ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2 +
          (n₁ + n₂ + n₃ + n₁₂₃) / 2 + (n₁ + n₂₃ + n₄ + N) / 2 +
          (n₂ + n₃ + n₄ + n₂₃₄) / 2) % 2 =
          ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) % 2 := by
        have e1 := hR.1.1.2.2.2
        have e2 := hR.1.2.1.2.2.2
        have e3 := hR.1.2.2.1.2.2.2
        have e4 := hR.1.2.2.2.2.2.2
        have e5 := hR.2.1.2.1.2.2.2
        have e6 := hR.2.1.2.2.1.2.2.2
        have e7 := hR.2.1.2.2.2.2.2.2
        have e8 := hR.2.2.2.1.2.2.2
        have e9 := hR.2.2.2.2.1.2.2.2
        unfold SpinLabel at *
        omega
      have hsign_eq : (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
          (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₁₂₃) / 2) *
          (-1 : ℝ) ^ ((n₁ + n₂₃ + n₄ + N) / 2) *
          (-1 : ℝ) ^ ((n₂ + n₃ + n₄ + n₂₃₄) / 2) =
          (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact neg_one_pow_eq_of_modEq hpar
      calc (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
            ((-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₁₂₃) / 2) *
              Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
              recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
            ((-1 : ℝ) ^ ((n₁ + n₂₃ + n₄ + N) / 2) *
              Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1)) *
              recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄) *
            ((-1 : ℝ) ^ ((n₂ + n₃ + n₄ + n₂₃₄) / 2) *
              Real.sqrt (((n₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1)) *
              recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄))
          = ((-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
              (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₁₂₃) / 2) *
              (-1 : ℝ) ^ ((n₁ + n₂₃ + n₄ + N) / 2) *
              (-1 : ℝ) ^ ((n₂ + n₃ + n₄ + n₂₃₄) / 2)) *
            (Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
              Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1)) *
              Real.sqrt (((n₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1))) *
            recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
            recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
            recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := by ring
        _ = _ := by rw [hsign_eq, hsq_prod]; ring
    · have hzero : recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
          recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
          recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ = 0 := by
        by_cases ha : tetAdmissible n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃
        · by_cases hb : tetAdmissible n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄
          · have hc : ¬ tetAdmissible n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := fun hc => hR ⟨ha, hb, hc⟩
            rw [recoupling6j_eq_zero_of_not_tetAdmissible hc, mul_zero]
          · rw [recoupling6j_eq_zero_of_not_tetAdmissible hb, mul_zero, zero_mul]
        · rw [recoupling6j_eq_zero_of_not_tetAdmissible ha, zero_mul, zero_mul]
      calc _ = (-1 : ℝ) ^ ((n₁₂ + n₃ + n₄ + N) / 2 + (n₁ + n₂ + n₃₄ + N) / 2) *
            ((-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₁₂₃) / 2) *
              Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
              ((-1 : ℝ) ^ ((n₁ + n₂₃ + n₄ + N) / 2) *
                Real.sqrt (((n₁₂₃ : ℝ) + 1) * ((n₂₃₄ : ℝ) + 1))) *
              ((-1 : ℝ) ^ ((n₂ + n₃ + n₄ + n₂₃₄) / 2) *
                Real.sqrt (((n₂₃ : ℝ) + 1) * ((n₃₄ : ℝ) + 1)))) *
            (recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
              recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
              recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄) := by ring
        _ = 0 := by rw [hzero, mul_zero]
        _ = K * ((-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) *
              ((n₂₃ : ℝ) + 1) *
              (recoupling6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
                recoupling6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
                recoupling6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄)) := by rw [hzero, mul_zero, mul_zero]
        _ = _ := by ring
  exact mul_left_cancel₀ hK_ne hmul_eq

assert_pure_kernel cgMatrix_conj
assert_pure_kernel cgEntry
assert_pure_kernel cgEntry_orthogonality
assert_pure_kernel cgEntry_completeness
assert_pure_kernel cgEntry_equivariant
assert_pure_kernel leftTriple
assert_pure_kernel rightTriple
assert_pure_kernel recouplingBlock
assert_pure_kernel recouplingBlock_equivariant
assert_pure_kernel recouplingBlock_eq_zero_of_ne
assert_pure_kernel recouplingCoeff
assert_pure_kernel recouplingBlock_eq_scalar
assert_pure_kernel recouplingCoeff_orthogonality_left
assert_pure_kernel recouplingCoeff_orthogonality_right
assert_pure_kernel recouplingCoeff_pentagon
assert_pure_kernel recoupling6j
assert_pure_kernel recoupling6j_orthogonality_left
assert_pure_kernel recoupling6j_orthogonality_right
assert_pure_kernel recoupling6j_biedenharn_elliott

assert_no_sorry cgMatrix_conj
assert_no_sorry cgEntry_orthogonality
assert_no_sorry cgEntry_completeness
assert_no_sorry recouplingBlock_eq_scalar
assert_no_sorry recouplingCoeff_orthogonality_left
assert_no_sorry recouplingCoeff_orthogonality_right
assert_no_sorry recouplingCoeff_pentagon
assert_no_sorry recoupling6j_orthogonality_left
assert_no_sorry recoupling6j_orthogonality_right
assert_no_sorry recoupling6j_biedenharn_elliott

end PhysProof.SU2Recoupling
