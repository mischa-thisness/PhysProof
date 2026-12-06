import PhysProof.Geometry.FiberBundle.Curvature

/-! su(3) Killing form (KillingForm) — Defines the Killing form K(X, Y) = trace(ad X ∘ ad Y) on the rescaled su(3) structure-constant algebra (gellMann) and pins three Cartan-plane. -/

namespace PhysProof.GaugeLieAlgebra

open PhysProof Finset

noncomputable def T3 : Fin 8 → ℝ := e8 2

noncomputable def e7 : Fin 8 → ℝ := e8 7

noncomputable def killingForm (X Y : Fin 8 → ℝ) : ℝ :=
  ∑ k, (bracketSC gellMann X (bracketSC gellMann Y (e8 k))) k

theorem killingForm_T3_T3 : killingForm T3 T3 = -3 := by
  unfold killingForm T3
  rw [Fin.sum_univ_eight]
  simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  norm_num

theorem killingForm_e7_e7 : killingForm e7 e7 = -9 := by
  unfold killingForm e7
  rw [Fin.sum_univ_eight]
  simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  norm_num

theorem killingForm_T3_e7 : killingForm T3 e7 = 0 := by
  unfold killingForm T3 e7
  rw [Fin.sum_univ_eight]
  simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  norm_num

theorem killingForm_cartan_diagonal :
    killingForm T3 T3 = -3 ∧ killingForm e7 e7 = -9 ∧ killingForm T3 e7 = 0 :=
  ⟨killingForm_T3_T3, killingForm_e7_e7, killingForm_T3_e7⟩

end PhysProof.GaugeLieAlgebra
