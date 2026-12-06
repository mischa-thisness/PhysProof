import PhysProof.Physics.Quantum.CoulombDiracQuantization

/-! Hydrogen — displayed finite-mass energy terms — Algebraic consequences of the displayed hydrogen mass terms in CODATA 2022 Eq. 30, using the derived Coulomb–Dirac energy. -/

set_option linter.style.longLine false

namespace PhysProof.CoulombFiniteMass

noncomputable def reducedMass (rho : ℝ) : ℝ := rho / (1 + rho)

noncomputable def quadraticEnergy (rho f : ℝ) : ℝ :=
  1 + rho + (f - 1) * reducedMass rho -
    (f - 1) ^ 2 * (reducedMass rho) ^ 2 / (2 * (1 + rho))

noncomputable def angularShift (x rho : ℝ) (n l : ℕ) (kappa : ℝ) : ℝ :=
  if l = 0 then 0 else
    x ^ 2 * reducedMass rho ^ 3 / (2 * (n : ℝ) ^ 3 * rho ^ 2 * kappa * (2 * l + 1))

noncomputable def displayedEnergy (x rho f : ℝ) (n l : ℕ) (kappa : ℝ) : ℝ :=
  quadraticEnergy rho f + angularShift x rho n l kappa

noncomputable def massCoefficient (x rho : ℝ) : ℝ := x * rho / (2 * (1 + rho) ^ 2)

noncomputable def binding (x rho : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  let b := CoulombDirac.scaledBinding x N k
  b + massCoefficient x rho * b ^ 2

theorem quadraticEnergy_eq_binding (a rho : ℝ) (N : ℕ) (k : ℝ)
    (ha : 0 < a) (hr : 0 < rho) :
    quadraticEnergy rho (CoulombDirac.energy a N k) =
      1 + rho - reducedMass rho * a ^ 2 * binding (a ^ 2) rho N k := by
  rw [CoulombDirac.energy_eq_scaledBinding a N k ha]
  unfold quadraticEnergy binding massCoefficient reducedMass
  field_simp [ne_of_gt (show 0 < 1 + rho by linarith)]
  <;> ring

theorem angular_centroid_cancels (x rho : ℝ) :
    (angularShift x rho 6 1 1 + 2 * angularShift x rho 6 1 (-2)) / 3 = 0 := by
  simp only [angularShift, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
  push_cast
  ring

noncomputable def transition12 (x rho : ℝ) : ℝ := binding x rho 0 1 - binding x rho 1 1
noncomputable def transition26 (x rho : ℝ) : ℝ :=
  binding x rho 1 1 - (binding x rho 5 1 + 2 * binding x rho 4 2) / 3
noncomputable def transitionRatio (x rho : ℝ) : ℝ := transition26 x rho / transition12 x rho

theorem transition12_matches_energy (a rho : ℝ) (ha : 0 < a) (hr : 0 < rho) :
    displayedEnergy (a ^ 2) rho (CoulombDirac.energy a 1 1) 2 0 (-1) -
      displayedEnergy (a ^ 2) rho (CoulombDirac.energy a 0 1) 1 0 (-1) =
      reducedMass rho * a ^ 2 * transition12 (a ^ 2) rho := by
  simp only [displayedEnergy, angularShift, ↓reduceIte, add_zero]
  rw [quadraticEnergy_eq_binding a rho 1 1 ha hr,
    quadraticEnergy_eq_binding a rho 0 1 ha hr]
  unfold transition12
  ring

theorem transition26_matches_energy (a rho : ℝ) (ha : 0 < a) (hr : 0 < rho) :
    (displayedEnergy (a ^ 2) rho (CoulombDirac.energy a 5 1) 6 1 1 +
      2 * displayedEnergy (a ^ 2) rho (CoulombDirac.energy a 4 2) 6 1 (-2)) / 3 -
      displayedEnergy (a ^ 2) rho (CoulombDirac.energy a 1 1) 2 0 (-1) =
      reducedMass rho * a ^ 2 * transition26 (a ^ 2) rho := by
  have hc := angular_centroid_cancels (a ^ 2) rho
  simp only [displayedEnergy]
  rw [quadraticEnergy_eq_binding a rho 5 1 ha hr,
    quadraticEnergy_eq_binding a rho 4 2 ha hr,
    quadraticEnergy_eq_binding a rho 1 1 ha hr]
  simp only [angularShift, ↓reduceIte] at hc ⊢
  unfold transition26
  linarith

theorem ratio_shift_identity (b1 b2 p q y : ℝ)
    (ht : b1 - b2 ≠ 0) (hd : b1 + y * b1 ^ 2 - (b2 + y * b2 ^ 2) ≠ 0) :
    ((b2 + y * b2 ^ 2) - ((p + y * p ^ 2) + 2 * (q + y * q ^ 2)) / 3) /
        (b1 + y * b1 ^ 2 - (b2 + y * b2 ^ 2)) -
      (b2 - (p + 2 * q) / 3) / (b1 - b2) =
      -y * ((b1 - (p + 2 * q) / 3) * (b2 - (p + 2 * q) / 3) +
        2 * (p - q) ^ 2 / 9) / (b1 + y * b1 ^ 2 - (b2 + y * b2 ^ 2)) := by
  generalize he : b1 + y * b1 ^ 2 - (b2 + y * b2 ^ 2) = d at *
  field_simp [ht, hd]
  rw [← he]
  ring

example : angularShift (1 / 4) 1836 1 0 (-1) = 0 := by norm_num [angularShift]
assert_pure_kernel quadraticEnergy_eq_binding
assert_pure_kernel angular_centroid_cancels
assert_pure_kernel ratio_shift_identity
end PhysProof.CoulombFiniteMass
