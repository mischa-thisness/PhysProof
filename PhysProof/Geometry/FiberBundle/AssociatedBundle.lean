import PhysProof.Geometry.FiberBundle.PrincipalBundle
import PhysProof.Geometry.FiberBundle.Connection
import Mathlib.Util.AssertNoSorry

/-! Associated Bundle, Simplified Model — The total space is the plain product P × F, not the quotient by G, and sections are functions M → F. They match equivariant maps P → F through a chosen section, without continuity. -/

noncomputable section

namespace PhysProof

def AssocTotalSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (F : Type*) (_rho : G → F → F) : Type _ :=
  P × F

def assocProjection
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (F : Type*) (rho : G → F → F) :
    AssocTotalSpace PB F rho → M :=
  fun pf => PB.proj pf.1

structure AssocSection
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (F : Type*) (_rho : G → F → F) where
  toFun : M → F

structure EquivariantMap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (F : Type*) (rho : G → F → F) where
  toFun : P → F
  equivariant : ∀ (p : P) (g : G),
    toFun (g • p) = rho g (toFun p)

theorem functions_equiv_equivariant_maps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (F : Type*) (rho : G → F → F)
    (hrho_one : ∀ v, rho 1 v = v)
    (hrho_mul : ∀ g₁ g₂ v, rho (g₁ * g₂) v = rho g₁ (rho g₂ v)) :
    Nonempty ((M → F) ≃ (EquivariantMap PB F rho)) := by
  choose σ hσ using PB.proj_surjective
  have fiber_elem : ∀ p : P, ∃ g : G, g • σ (PB.proj p) = p :=
    fun p => PB.action_transitive _ p (hσ _)
  choose g_of hg_of using fiber_elem
  have g_of_σ : ∀ x : M, g_of (σ x) = 1 := by
    intro x
    have h : g_of (σ x) • σ (PB.proj (σ x)) = σ x := hg_of (σ x)
    rw [hσ x] at h
    exact PB.action_free (σ x) (g_of (σ x)) h
  have g_of_smul : ∀ (p : P) (g : G), g_of (g • p) = g * g_of p := by
    intro p g
    have hproj : PB.proj (g • p) = PB.proj p := PB.action_preserves_fiber p g
    have h1 : g_of (g • p) • σ (PB.proj (g • p)) = g • p := hg_of (g • p)
    have h2 : (g * g_of p) • σ (PB.proj (g • p)) = g • p := by
      rw [hproj, mul_smul, hg_of p]
    have key : (g_of (g • p))⁻¹ * (g * g_of p) = 1 := by
      apply PB.action_free (σ (PB.proj (g • p)))
      calc ((g_of (g • p))⁻¹ * (g * g_of p)) • σ (PB.proj (g • p))
          = (g_of (g • p))⁻¹ • ((g * g_of p) • σ (PB.proj (g • p))) := by rw [mul_smul]
        _ = (g_of (g • p))⁻¹ • (g • p) := by rw [h2]
        _ = (g_of (g • p))⁻¹ • (g_of (g • p) • σ (PB.proj (g • p))) := by rw [h1]
        _ = ((g_of (g • p))⁻¹ * g_of (g • p)) • σ (PB.proj (g • p)) := by rw [mul_smul]
        _ = (1 : G) • σ (PB.proj (g • p)) := by rw [inv_mul_cancel]
        _ = σ (PB.proj (g • p)) := one_smul G _
    calc g_of (g • p) = g_of (g • p) * 1 := (mul_one _).symm
      _ = g_of (g • p) * ((g_of (g • p))⁻¹ * (g * g_of p)) := by rw [key]
      _ = g * g_of p := by group
  exact ⟨{
    toFun := fun v => {
      toFun := fun p => rho (g_of p) (v (PB.proj p))
      equivariant := by
        intro p g
        rw [PB.action_preserves_fiber p g, g_of_smul, hrho_mul]
    }
    invFun := fun f => fun x => f.toFun (σ x)
    left_inv := by
      intro v
      funext x
      simp only
      rw [hσ x, g_of_σ x, hrho_one]
    right_inv := by
      intro f
      suffices h : (fun p => rho (g_of p) (f.toFun (σ (PB.proj p)))) = f.toFun by
        cases f; simp only [EquivariantMap.mk.injEq]; exact h
      funext p
      rw [← f.equivariant (σ (PB.proj p)) (g_of p), hg_of p]
  }⟩

theorem sections_equiv_equivariant_maps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (F : Type*) (rho : G → F → F)
    (hrho_one : ∀ v, rho 1 v = v)
    (hrho_mul : ∀ g₁ g₂ v, rho (g₁ * g₂) v = rho g₁ (rho g₂ v)) :
    Nonempty ((AssocSection PB F rho) ≃ (EquivariantMap PB F rho)) := by
  obtain ⟨e⟩ := functions_equiv_equivariant_maps PB F rho hrho_one hrho_mul
  exact ⟨{
    toFun := fun s => e s.toFun
    invFun := fun f => ⟨e.symm f⟩
    left_inv := by
      intro s
      simp [Equiv.symm_apply_apply]
    right_inv := by
      intro f
      simp [Equiv.apply_symm_apply]
  }⟩

def AdjointBundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M) : Type _ :=
  AssocTotalSpace PB (LieAlgebraOf G) (adjointAction G)

def CovariantDerivativeAssoc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (F : Type*) [AddCommGroup F] [Module ℝ F]
    (_rho : G → F → F)
    (_omega : ConnectionForm G P M PB) :
    Type _ :=
  (M → F) → M → TangentData M → F

def FrameBundle (_E : Type*) [TopologicalSpace _E]
    (n : ℕ) (M : Type*) [TopologicalSpace M] : Type _ :=
  M × (Fin n → Fin n → ℝ)

end PhysProof

end

namespace PhysProof

end PhysProof

namespace PhysProof
assert_no_sorry AdjointBundle
assert_no_sorry AssocTotalSpace
assert_no_sorry CovariantDerivativeAssoc
assert_no_sorry FrameBundle
assert_no_sorry assocProjection
assert_no_sorry functions_equiv_equivariant_maps
assert_no_sorry sections_equiv_equivariant_maps
end PhysProof
