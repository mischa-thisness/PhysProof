import PhysProof.Foundations.Units

/-! Physical Constants — Fundamental constants (hbar, c, G) as typed physical quantities with dimensional safety. -/

namespace PhysProof

namespace PhysConst

open Dimension

def hbar : Quantity action := Quantity.ofReal action 1

theorem hbar_pos : (0 : ℝ) < hbar.val := by norm_num [hbar]

def c : Quantity velocity := Quantity.ofReal velocity 1

theorem c_pos : (0 : ℝ) < c.val := by norm_num [c]

def G_dim : Dimension := ⟨3, -1, -2, 0, 0, 0, 0⟩

def G : Quantity G_dim := Quantity.ofReal G_dim 1

theorem G_pos : (0 : ℝ) < G.val := by norm_num [G]

def e_charge : Quantity charge := Quantity.ofReal charge 1

def kB_dim : Dimension := ⟨2, 1, -2, 0, -1, 0, 0⟩

def kB : Quantity kB_dim := Quantity.ofReal kB_dim 1

end PhysConst

class NaturalUnits where
  hbar_eq_one : PhysConst.hbar.val = 1
  c_eq_one    : PhysConst.c.val = 1

class PlanckUnits extends NaturalUnits where
  G_eq_one : PhysConst.G.val = 1

end PhysProof
