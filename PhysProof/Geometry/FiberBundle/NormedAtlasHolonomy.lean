import PhysProof.Geometry.FiberBundle.NormedBaseAtlas

/-! Normed Atlas Holonomy — `NormedBaseAtlas.lean` proves that along every covered `C¹` base path in a real normed space `E` a `NormedTransportAtlas` has exactly one horizontal section from each starting. -/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace PhysProof.UnitaryBundleLift

example : (⊤ : WithTop ℕ∞) = ω := rfl

namespace BaseIntervalPath
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def const (x : E) (a b : ℝ) : BaseIntervalPath E a b where
  pos := fun _ => x
  vel := fun _ => 0
  deriv := fun t _ => hasDerivWithinAt_const t _ x
  cont_vel := continuousOn_const

@[simp] theorem const_pos (x : E) (a b t : ℝ) : (const x a b).pos t = x := rfl

end BaseIntervalPath

namespace OpenBaseConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]

theorem horizontal_const (P : OpenBaseConnection E 𝔸) (x : E) (a b : ℝ) (w : 𝔸) :
    P.Horizontal (BaseIntervalPath.const x a b) (fun _ => w) := by
  intro t _
  have h0 : P.along (BaseIntervalPath.const x a b) t = 0 := by
    simp [OpenBaseConnection.along, BaseIntervalPath.const]
  rw [h0, zero_mul, neg_zero]
  exact hasDerivWithinAt_const t _ w

theorem Horizontal.mul_const {P : OpenBaseConnection E 𝔸} {a b : ℝ}
    {γ : BaseIntervalPath E a b} {g : ℝ → 𝔸} (hg : P.Horizontal γ g) (c : 𝔸) :
    P.Horizontal γ (fun t => g t * c) := by
  intro t ht
  have := (hg t ht).mul_const c
  simpa [mul_assoc, neg_mul] using this

end OpenBaseConnection

namespace NormedTransportAtlas
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
variable [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
variable {F : E → Type*} {ι : Type*} (B : NormedTransportAtlas E 𝔸 F ι)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem isHorizontal_const (x : E) {a b : ℝ} (z : F x) :
    B.IsHorizontal (BaseIntervalPath.const x a b) (fun _ => z) := by
  intro c d p
  exact ⟨fun _ => (B.coord p.chart x z : 𝔸),
    OpenBaseConnection.horizontal_const _ x c d _, fun _ _ => rfl⟩

def transport [CompleteSpace 𝔸] {a b : ℝ} (γ : BaseIntervalPath E a b) (hab : a ≤ b)
    (hcov : B.Covers γ) (z : F (γ.pos a)) : F (γ.pos b) :=
  (B.existsUnique_horizontal γ hab hcov z).exists.choose ⟨b, hab, le_rfl⟩

theorem transport_spec [CompleteSpace 𝔸] {a b : ℝ} (γ : BaseIntervalPath E a b)
    (hab : a ≤ b) (hcov : B.Covers γ) (z : F (γ.pos a))
    {f : (t : Icc a b) → F (γ.pos t)} (hf : B.IsHorizontal γ f)
    (h0 : f ⟨a, le_rfl, hab⟩ = z) : B.transport γ hab hcov z = f ⟨b, hab, le_rfl⟩ := by
  obtain ⟨_, _, hu⟩ := B.existsUnique_horizontal γ hab hcov z
  have hs := (B.existsUnique_horizontal γ hab hcov z).exists.choose_spec
  have e := (hu _ hs).trans (hu f ⟨hf, h0⟩).symm
  exact congrFun e ⟨b, hab, le_rfl⟩

theorem transport_const [CompleteSpace 𝔸] (x : E) {a b : ℝ} (hab : a ≤ b)
    (hcov : B.Covers (BaseIntervalPath.const x a b)) (z : F x) :
    B.transport (BaseIntervalPath.const x a b) hab hcov z = z :=
  B.transport_spec (BaseIntervalPath.const x a b) hab hcov z (f := fun _ => z)
    (B.isHorizontal_const x z) rfl

def rmul (i : ι) (x : E) (z : F x) (h : unitary 𝔸) : F x :=
  (B.coord i x).symm (B.coord i x z * h)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem coord_rmul {i j : ι} {x : E} (hi : x ∈ (B.connection i).domain)
    (hj : x ∈ (B.connection j).domain) (z : F x) (h : unitary 𝔸) :
    B.coord j x (B.rmul i x z h) = B.coord j x z * h := by
  apply Subtype.ext
  have e1 := B.coord_change i j x ⟨hi, hj⟩ (B.rmul i x z h)
  have e2 := B.coord_change i j x ⟨hi, hj⟩ z
  have e3 : B.coord i x (B.rmul i x z h) = B.coord i x z * h := by
    simp only [rmul, Equiv.apply_symm_apply]
  rw [e1, e3]
  change (B.change i j).val x * ((B.coord i x z : 𝔸) * (h : 𝔸)) =
    (B.coord j x z : 𝔸) * (h : 𝔸)
  rw [e2, mul_assoc]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem rmul_indep {i j : ι} {x : E} (hi : x ∈ (B.connection i).domain)
    (hj : x ∈ (B.connection j).domain) (z : F x) (h : unitary 𝔸) :
    B.rmul i x z h = B.rmul j x z h := by
  apply (B.coord j x).injective
  rw [B.coord_rmul hi hj, rmul, Equiv.apply_symm_apply]

def rmulSection {a b : ℝ} {γ : BaseIntervalPath E a b} (hcov : B.Covers γ)
    (f : (t : Icc a b) → F (γ.pos t)) (h : unitary 𝔸) : (t : Icc a b) → F (γ.pos t) :=
  fun t => B.rmul (Classical.choose (hcov t t.2)) (γ.pos t) (f t) h

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem IsHorizontal.rmulSection {a b : ℝ} {γ : BaseIntervalPath E a b}
    (hcov : B.Covers γ) {f : (t : Icc a b) → F (γ.pos t)} (hf : B.IsHorizontal γ f)
    (h : unitary 𝔸) : B.IsHorizontal γ (B.rmulSection hcov f h) := by
  intro c d p
  obtain ⟨g, hg, heq⟩ := hf p
  refine ⟨fun t => g t * (h : 𝔸), hg.mul_const _, fun t ht => ?_⟩
  have hmem : t ∈ Icc a b := p.subset ht
  change ((B.coord p.chart (γ.pos t))
      (B.rmul (Classical.choose (hcov t hmem)) (γ.pos t) (f ⟨t, hmem⟩) h) : 𝔸) = g t * h
  rw [B.coord_rmul (Classical.choose_spec (hcov t hmem)) (p.contains t ht)]
  exact congrArg (· * (h : 𝔸)) (heq t ht)

theorem transport_rmul [CompleteSpace 𝔸] {a b : ℝ} (γ : BaseIntervalPath E a b)
    (hab : a ≤ b) (hcov : B.Covers γ) {i j : ι}
    (hi : γ.pos a ∈ (B.connection i).domain) (hj : γ.pos b ∈ (B.connection j).domain)
    (z : F (γ.pos a)) (h : unitary 𝔸) :
    B.transport γ hab hcov (B.rmul i (γ.pos a) z h) =
      B.rmul j (γ.pos b) (B.transport γ hab hcov z) h := by
  have hs := (B.existsUnique_horizontal γ hab hcov z).exists.choose_spec
  set f := (B.existsUnique_horizontal γ hab hcov z).exists.choose
  have hfh : B.IsHorizontal γ (B.rmulSection hcov f h) :=
    IsHorizontal.rmulSection B hcov hs.1 h
  rw [B.transport_spec γ hab hcov _ hfh]
  · change B.rmul _ (γ.pos b) (f ⟨b, hab, le_rfl⟩) h =
      B.rmul j (γ.pos b) (f ⟨b, hab, le_rfl⟩) h
    exact B.rmul_indep (Classical.choose_spec (hcov b ⟨hab, le_rfl⟩)) hj _ h
  · change B.rmul _ (γ.pos a) (f ⟨a, le_rfl, hab⟩) h = B.rmul i (γ.pos a) z h
    rw [hs.2]
    exact B.rmul_indep (Classical.choose_spec (hcov a ⟨le_rfl, hab⟩)) hi _ h

def chartTransport [CompleteSpace 𝔸] (i : ι) {a b : ℝ} (γ : BaseIntervalPath E a b)
    (hab : a ≤ b) (hcov : B.Covers γ) : unitary 𝔸 :=
  B.coord i (γ.pos b) (B.transport γ hab hcov ((B.coord i (γ.pos a)).symm 1))

theorem coord_transport [CompleteSpace 𝔸] (i : ι) {a b : ℝ} (γ : BaseIntervalPath E a b)
    (hab : a ≤ b) (hcov : B.Covers γ) (hia : γ.pos a ∈ (B.connection i).domain)
    (hib : γ.pos b ∈ (B.connection i).domain) (z : F (γ.pos a)) :
    B.coord i (γ.pos b) (B.transport γ hab hcov z) =
      B.chartTransport i γ hab hcov * B.coord i (γ.pos a) z := by
  have hz : B.rmul i (γ.pos a) ((B.coord i (γ.pos a)).symm 1) (B.coord i (γ.pos a) z) = z := by
    apply (B.coord i (γ.pos a)).injective
    simp [rmul]
  conv_lhs => rw [← hz]
  rw [B.transport_rmul γ hab hcov hia hib, rmul, Equiv.apply_symm_apply]
  rfl

def loopHolonomySet [CompleteSpace 𝔸] (i : ι) (x : E) : Set (unitary 𝔸) :=
  {H | ∃ (γ : BaseIntervalPath E 0 1) (hcov : B.Covers γ),
    γ.pos 0 = x ∧ γ.pos 1 = x ∧ B.chartTransport i γ zero_le_one hcov = H}

theorem one_mem_loopHolonomySet [CompleteSpace 𝔸] (i : ι) (x : E)
    (hx : x ∈ (B.connection i).domain) : (1 : unitary 𝔸) ∈ B.loopHolonomySet i x := by
  refine ⟨BaseIntervalPath.const x 0 1, fun _ _ => ⟨i, hx⟩, rfl, rfl, ?_⟩
  exact (congrArg (B.coord i x) (B.transport_const x zero_le_one _ _)).trans
    (Equiv.apply_symm_apply _ _)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem coord_cast (i : ι) {x y : E} (h : x = y) (z : F x) :
    B.coord i y (cast (congrArg F h) z) = B.coord i x z := by
  subst h; rfl

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem rmul_cast (i : ι) {x y : E} (h : x = y) (z : F x) (g : unitary 𝔸) :
    B.rmul i y (cast (congrArg F h) z) g = cast (congrArg F h) (B.rmul i x z g) := by
  subst h; rfl

theorem transport_reverse_heq [CompleteSpace 𝔸] (γ : BaseIntervalPath E 0 1)
    (hcov : B.Covers γ) (w : F (γ.pos 0)) (e : F (γ.pos 1) = F (γ.reverse.pos 0)) :
    HEq (B.transport γ.reverse zero_le_one (Covers.reverse B γ hcov)
      (cast e (B.transport γ zero_le_one hcov w))) w := by
  have hs := (B.existsUnique_horizontal γ zero_le_one hcov w).exists.choose_spec
  have hrev : B.IsHorizontal γ.reverse
      (reverseLift γ (B.existsUnique_horizontal γ zero_le_one hcov w).exists.choose) :=
    IsHorizontal.reverse B γ hs.1
  have h0 : reverseLift γ (B.existsUnique_horizontal γ zero_le_one hcov w).exists.choose
      ⟨0, le_rfl, zero_le_one⟩ = cast e (B.transport γ zero_le_one hcov w) := by
    apply eq_of_heq
    exact (reverseLift_initial γ zero_le_one _).trans (cast_heq e _).symm
  rw [B.transport_spec γ.reverse zero_le_one _ _ hrev h0]
  exact (reverseLift_final γ zero_le_one _).trans (heq_of_eq hs.2)

inductive PathChain : E → E → Type u
  | nil {x y : E} (h : x = y) : PathChain x y
  | cons {x y : E} (γ : BaseIntervalPath E 0 1) (hcov : B.Covers γ) (h0 : γ.pos 0 = x)
      (rest : PathChain (γ.pos 1) y) : PathChain x y

variable {B}

def PathChain.eval [CompleteSpace 𝔸] : {x y : E} → B.PathChain x y → F x → F y
  | _, _, .nil h, z => cast (congrArg F h) z
  | _, _, .cons γ hcov h0 rest, z =>
      rest.eval (B.transport γ zero_le_one hcov (cast (congrArg F h0.symm) z))

def PathChain.append : {x y w : E} → B.PathChain x y → B.PathChain y w → B.PathChain x w
  | _, _, _, .nil h, d => h ▸ d
  | _, _, _, .cons γ hcov h0 rest, d => .cons γ hcov h0 (rest.append d)

def PathChain.reverse : {x y : E} → B.PathChain x y → B.PathChain y x
  | _, _, .nil h => .nil h.symm
  | _, _, .cons γ hcov h0 rest =>
      rest.reverse.append (.cons γ.reverse (Covers.reverse B γ hcov)
        (BaseIntervalPath.reverse_pos_start γ)
        (.nil ((BaseIntervalPath.reverse_pos_end γ).trans h0)))

theorem PathChain.eval_append [CompleteSpace 𝔸] {x y : E} (c : B.PathChain x y) :
    ∀ {w : E} (d : B.PathChain y w) (z : F x), (c.append d).eval z = d.eval (c.eval z) := by
  induction c with
  | nil h => intro w d z; subst h; rfl
  | cons γ hcov h0 rest ih => intro w d z; exact ih d _

theorem PathChain.eval_rmul [CompleteSpace 𝔸] {x y : E} (c : B.PathChain x y) :
    ∀ {i j : ι} (_hi : x ∈ (B.connection i).domain) (_hj : y ∈ (B.connection j).domain)
      (z : F x) (g : unitary 𝔸), c.eval (B.rmul i x z g) = B.rmul j y (c.eval z) g := by
  induction c with
  | nil h =>
    intro i j hi hj z g
    subst h
    exact B.rmul_indep hi hj z g
  | cons γ hcov h0 rest ih =>
    intro i j hi hj z g
    obtain ⟨k, hk⟩ := hcov 1 ⟨zero_le_one, le_rfl⟩
    have hi' : γ.pos 0 ∈ (B.connection i).domain := h0 ▸ hi
    change rest.eval (B.transport γ zero_le_one hcov
        (cast (congrArg F h0.symm) (B.rmul i _ z g))) =
      B.rmul j _ (rest.eval (B.transport γ zero_le_one hcov (cast (congrArg F h0.symm) z))) g
    rw [← B.rmul_cast i h0.symm z g, B.transport_rmul γ zero_le_one hcov hi' hk]
    exact ih hk hj _ g

theorem PathChain.eval_reverse [CompleteSpace 𝔸] {x y : E} (c : B.PathChain x y) :
    ∀ z : F x, c.reverse.eval (c.eval z) = z := by
  induction c with
  | nil h => intro z; subst h; rfl
  | cons γ hcov h0 rest ih =>
    intro z
    change (rest.reverse.append _).eval (rest.eval _) = z
    rw [PathChain.eval_append, ih]
    apply eq_of_heq
    exact (cast_heq _ _).trans ((B.transport_reverse_heq γ hcov _ _).trans (cast_heq _ _))

variable (B)

def chainHol [CompleteSpace 𝔸] (i : ι) {x : E} (c : B.PathChain x x) : unitary 𝔸 :=
  B.coord i x (c.eval ((B.coord i x).symm 1))

theorem coord_chain_eval [CompleteSpace 𝔸] (i : ι) {x : E} (hx : x ∈ (B.connection i).domain)
    (c : B.PathChain x x) (z : F x) :
    B.coord i x (c.eval z) = B.chainHol i c * B.coord i x z := by
  have hz : B.rmul i x ((B.coord i x).symm 1) (B.coord i x z) = z := by
    apply (B.coord i x).injective
    simp [rmul]
  conv_lhs => rw [← hz]
  rw [PathChain.eval_rmul c hx hx, rmul, Equiv.apply_symm_apply]
  rfl

theorem chainHol_append [CompleteSpace 𝔸] (i : ι) {x : E} (hx : x ∈ (B.connection i).domain)
    (c d : B.PathChain x x) : B.chainHol i (c.append d) = B.chainHol i d * B.chainHol i c := by
  change B.coord i x ((c.append d).eval ((B.coord i x).symm 1)) = _
  rw [PathChain.eval_append, B.coord_chain_eval i hx d]
  rfl

theorem chainHol_nil [CompleteSpace 𝔸] (i : ι) (x : E) :
    B.chainHol i (PathChain.nil (rfl : x = x)) = 1 :=
  Equiv.apply_symm_apply _ _

theorem chainHol_reverse [CompleteSpace 𝔸] (i : ι) {x : E} (hx : x ∈ (B.connection i).domain)
    (c : B.PathChain x x) : B.chainHol i c.reverse = (B.chainHol i c)⁻¹ := by
  have h1 : B.chainHol i (c.append c.reverse) = 1 := by
    change B.coord i x ((c.append c.reverse).eval ((B.coord i x).symm 1)) = 1
    rw [PathChain.eval_append, PathChain.eval_reverse, Equiv.apply_symm_apply]
  rw [B.chainHol_append i hx] at h1
  exact eq_inv_of_mul_eq_one_left h1

def holonomySubgroup [CompleteSpace 𝔸] (i : ι) (x : E) (hx : x ∈ (B.connection i).domain) :
    Subgroup (unitary 𝔸) where
  carrier := {H | ∃ c : B.PathChain x x, B.chainHol i c = H}
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨d.append c, B.chainHol_append i hx d c⟩
  one_mem' := ⟨.nil rfl, B.chainHol_nil i x⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c.reverse, B.chainHol_reverse i hx c⟩

theorem mem_holonomySubgroup [CompleteSpace 𝔸] (i : ι) (x : E)
    (hx : x ∈ (B.connection i).domain) (H : unitary 𝔸) :
    H ∈ B.holonomySubgroup i x hx ↔ ∃ c : B.PathChain x x, B.chainHol i c = H := Iff.rfl

theorem chartTransport_mem_holonomySubgroup [CompleteSpace 𝔸] (i : ι) (x : E)
    (hx : x ∈ (B.connection i).domain) (γ : BaseIntervalPath E 0 1) (hcov : B.Covers γ)
    (h0 : γ.pos 0 = x) (h1 : γ.pos 1 = x) :
    B.chartTransport i γ zero_le_one hcov ∈ B.holonomySubgroup i x hx := by
  refine ⟨.cons γ hcov h0 (.nil h1), ?_⟩
  subst h0
  change B.coord i _ (cast (congrArg F h1) (B.transport γ zero_le_one hcov
      (cast (congrArg F rfl) ((B.coord i _).symm 1)))) = _
  rw [B.coord_cast i h1]
  rfl

theorem loopHolonomySet_subset_holonomySubgroup [CompleteSpace 𝔸] (i : ι) (x : E)
    (hx : x ∈ (B.connection i).domain) :
    B.loopHolonomySet i x ⊆ B.holonomySubgroup i x hx := by
  rintro _ ⟨γ, hcov, h0, h1, rfl⟩
  exact B.chartTransport_mem_holonomySubgroup i x hx γ hcov h0 h1

end NormedTransportAtlas

namespace QuaternionRectangleAtlas
open NormedTransportAtlas

abbrev Pl := ℝ × ℝ

def A : Pl →L[ℝ] Quaternion ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight quatI +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight quatJ

@[simp] theorem A_apply (v : Pl) : A v = v.1 • quatI + v.2 • quatJ := by simp [A]

def conn : OpenBaseConnection Pl (Quaternion ℝ) where
  domain := univ
  isOpen_domain := isOpen_univ
  form := fun _ => A
  smooth := contDiffOn_const
  anti := by
    intro x _ v
    simp only [A_apply, star_add, star_smul, star_trivial, star_quatI, star_quatJ, smul_neg,
      neg_add]

def atlas : NormedTransportAtlas Pl (Quaternion ℝ) (fun _ => unitary (Quaternion ℝ)) Unit :=
  .ofFrames conn rfl (fun _ => .identity) (fun _ => univ) (fun _ => isOpen_univ)

theorem form_eq (i : Unit) (x v : Pl) : (atlas.connection i).form x v = A v := by
  simp [atlas, NormedTransportAtlas.ofFrames, OpenBaseConnection.onDomain,
    BaseUnitaryFrame.gauge, BaseUnitaryFrame.gaugeForm_apply, BaseUnitaryFrame.identity, conn]

theorem coord_val (i : Unit) (x : Pl) (v : unitary (Quaternion ℝ)) :
    ((atlas.coord i x v : unitary (Quaternion ℝ)) : Quaternion ℝ) = v := by
  simp [atlas, NormedTransportAtlas.ofFrames, BaseUnitaryFrame.coordinates,
    BaseUnitaryFrame.identity]

theorem coord_symm_val (i : Unit) (x : Pl) (v : unitary (Quaternion ℝ)) :
    (((atlas.coord i x).symm v : unitary (Quaternion ℝ)) : Quaternion ℝ) = v := by
  have h1 : ∀ h, (⟨1, h⟩ : unitary (Quaternion ℝ)) = 1 := fun _ => rfl
  simp [atlas, NormedTransportAtlas.ofFrames, BaseUnitaryFrame.coordinates,
    BaseUnitaryFrame.identity, h1]

def seg (p q : Pl) : BaseIntervalPath Pl 0 1 where
  pos := fun t => p + t • (q - p)
  vel := fun _ => q - p
  deriv := fun t _ => by
    have h := ((hasDerivAt_id t).smul_const (q - p)).const_add p
    simpa using h.hasDerivWithinAt
  cont_vel := continuousOn_const

theorem seg_start (p q : Pl) : (seg p q).pos 0 = p := by simp [seg]
theorem seg_end (p q : Pl) : (seg p q).pos 1 = q := by simp [seg]

theorem transport_seg (p q : Pl) (hcov : atlas.Covers (seg p q))
    (z : unitary (Quaternion ℝ)) :
    ((atlas.transport (seg p q) zero_le_one hcov z : unitary (Quaternion ℝ)) : Quaternion ℝ) =
      NormedSpace.exp (-(A (q - p))) * (z : Quaternion ℝ) := by
  have hs := (atlas.existsUnique_horizontal (seg p q) zero_le_one hcov z).exists.choose_spec
  let pc : atlas.Piece (seg p q) 0 1 :=
    { lower := le_rfl, upper := le_rfl, ordered := zero_le_one, chart := (),
      contains := fun _ _ => mem_univ _ }
  have hm := IsHorizontal.map_eq atlas (seg p q) hs.1 pc
  rw [hs.2] at hm
  have ht : atlas.transport (seg p q) zero_le_one hcov z = pc.map z := hm.symm
  rw [ht]
  have hg : (atlas.connection ()).Horizontal ((seg p q).restrict (Icc_subset_Icc le_rfl le_rfl))
      (fun t => NormedSpace.exp (-(t • A (q - p))) *
        ((atlas.coord () ((seg p q).pos 0) z : unitary _) : Quaternion ℝ)) := by
    intro t ht
    have h := (hasDerivWithinAt_exp_neg_smul (A (q - p)) 1 t ht).mul_const
      ((atlas.coord () ((seg p q).pos 0) z : unitary _) : Quaternion ℝ)
    have hal : (atlas.connection ()).along ((seg p q).restrict (Icc_subset_Icc le_rfl le_rfl)) t
        = A (q - p) := by
      simp only [OpenBaseConnection.along, BaseIntervalPath.restrict, seg, form_eq]
    rw [hal]
    simpa only [neg_mul, mul_assoc] using h
  have he := (atlas.connection ()).transport_eq
    ((seg p q).restrict (Icc_subset_Icc le_rfl le_rfl)) zero_le_one
    (fun _ _ => mem_univ _) (atlas.coord () ((seg p q).pos 0) z) hg (by simp)
  change (((atlas.coord () ((seg p q).pos 1)).symm ((atlas.connection ()).transport
      ((seg p q).restrict (Icc_subset_Icc le_rfl le_rfl)) zero_le_one (fun _ _ => mem_univ _)
      (atlas.coord () ((seg p q).pos 0) z)) : unitary _) : Quaternion ℝ) = _
  rw [coord_symm_val, he, one_smul, coord_val]

def rect (S T : ℝ) : atlas.PathChain ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) :=
  .cons (seg (0, 0) (S, 0)) (show atlas.Covers _ from fun _ _ => ⟨(), mem_univ _⟩) (seg_start _ _)
  (.cons (seg (S, 0) (S, T)) (show atlas.Covers _ from fun _ _ => ⟨(), mem_univ _⟩)
    ((seg_start (S, 0) (S, T)).trans (seg_end (0, 0) (S, 0)).symm)
  (.cons (seg (S, T) (0, T)) (show atlas.Covers _ from fun _ _ => ⟨(), mem_univ _⟩)
    ((seg_start (S, T) (0, T)).trans (seg_end (S, 0) (S, T)).symm)
  (.cons (seg (0, T) (0, 0)) (show atlas.Covers _ from fun _ _ => ⟨(), mem_univ _⟩)
    ((seg_start (0, T) (0, 0)).trans (seg_end (S, T) (0, T)).symm)
  (.nil (seg_end (0, T) (0, 0))))))

theorem rect_hol (S T : ℝ) :
    ((atlas.chainHol () (rect S T) : unitary (Quaternion ℝ)) : Quaternion ℝ) =
      rectHolonomy quatI quatJ S T := by
  simp only [NormedTransportAtlas.chainHol, rect, NormedTransportAtlas.PathChain.eval, cast_eq,
    coord_val, coord_symm_val, transport_seg]
  simp [rectHolonomy, mul_assoc]

theorem holonomy_nontrivial :
    ∃ H ∈ atlas.holonomySubgroup () ((0 : ℝ), (0 : ℝ)) (mem_univ _),
      (H : Quaternion ℝ) ≠ 1 :=
  ⟨_, (atlas.mem_holonomySubgroup () _ _ _).mpr ⟨rect (Real.pi / 2) (Real.pi / 2), rfl⟩,
    by rw [rect_hol]; exact rectHolonomy_quatI_quatJ_ne_one⟩

end QuaternionRectangleAtlas

namespace FourDimHolonomyExample
open FourDimAtlasExample

theorem one_mem_4d : (1 : unitary (Quaternion ℝ)) ∈
    atlas.loopHolonomySet false (NormedBaseExample.path.pos 0) :=
  atlas.one_mem_loopHolonomySet false _ (by change (0 : ℝ) ^ 1 < 3 / 4; norm_num)

theorem transport_rmul_4d (z h : unitary (Quaternion ℝ)) :
    atlas.transport NormedBaseExample.path zero_le_one covers
        (atlas.rmul false (NormedBaseExample.path.pos 0) z h) =
      atlas.rmul true (NormedBaseExample.path.pos 1)
        (atlas.transport NormedBaseExample.path zero_le_one covers z) h :=
  atlas.transport_rmul _ zero_le_one covers
    (by change (0 : ℝ) ^ 1 < 3 / 4; norm_num) (by change 1 / 4 < (1 : ℝ) ^ 1; norm_num) z h

def lmul (i : Bool) (x : Base) (z : unitary (Quaternion ℝ)) (h : unitary (Quaternion ℝ)) :
    unitary (Quaternion ℝ) :=
  (atlas.coord i x).symm (h * atlas.coord i x z)

def unitJ : unitary (Quaternion ℝ) :=
  ⟨quatJ, by
    rw [Unitary.mem_iff]
    constructor <;> ext <;> simp [quatJ]⟩

def mid : Base := fun _ => 1 / 2

theorem mid_mem (i : Bool) : mid ∈ (atlas.connection i).domain := by
  cases i
  · change (1 / 2 : ℝ) < 3 / 4; norm_num
  · change (1 / 4 : ℝ) < 1 / 2; norm_num

theorem coord_val (i : Bool) (x : Base) (z : unitary (Quaternion ℝ)) :
    ((FourDimAtlasExample.atlas.coord i x z : unitary (Quaternion ℝ)) : Quaternion ℝ) =
      (frames i).val x * z := rfl

theorem coord_symm_val (i : Bool) (x : Base) (z : unitary (Quaternion ℝ)) :
    (((FourDimAtlasExample.atlas.coord i x).symm z : unitary (Quaternion ℝ)) : Quaternion ℝ) =
      star ((frames i).val x) * z := rfl

theorem lmul_chart_dependent : lmul false mid 1 unitJ ≠ lmul true mid 1 unitJ := by
  intro h
  have hv : (star ((frames false).val mid) * (quatJ * ((frames false).val mid * 1))).imK =
      (star ((frames true).val mid) * (quatJ * ((frames true).val mid * 1))).imK :=
    congrArg (fun u : unitary (Quaternion ℝ) => ((u : Quaternion ℝ)).imK) h
  have hs : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  simp only [frames, BaseUnitaryFrame.identity, QuaternionBase.movingFourFrame,
    SmoothUnitaryFrame.rotating, mid] at hv
  simp [quatJ, quatI] at hv
  nlinarith [mul_pos hc hs]

end FourDimHolonomyExample

example (z : unitary (Quaternion ℝ)) :
    FourDimAtlasExample.atlas.transport (BaseIntervalPath.const (NormedBaseExample.path.pos 0) 0 1)
      zero_le_one (fun _ _ => ⟨false, by change (0 : ℝ) ^ 1 < 3 / 4; norm_num⟩) z = z :=
  FourDimAtlasExample.atlas.transport_const _ zero_le_one _ z

example : (1 : unitary (Quaternion ℝ)) ∈
    QuaternionRectangleAtlas.atlas.holonomySubgroup () ((0 : ℝ), (0 : ℝ)) (mem_univ _) :=
  Subgroup.one_mem _

assert_pure_kernel BaseIntervalPath.const
assert_pure_kernel OpenBaseConnection.horizontal_const
assert_pure_kernel OpenBaseConnection.Horizontal.mul_const
assert_pure_kernel NormedTransportAtlas.isHorizontal_const
assert_pure_kernel NormedTransportAtlas.transport
assert_pure_kernel NormedTransportAtlas.transport_spec
assert_pure_kernel NormedTransportAtlas.transport_const
assert_pure_kernel NormedTransportAtlas.coord_rmul
assert_pure_kernel NormedTransportAtlas.rmul_indep
assert_pure_kernel NormedTransportAtlas.IsHorizontal.rmulSection
assert_pure_kernel NormedTransportAtlas.transport_rmul
assert_pure_kernel NormedTransportAtlas.coord_transport
assert_pure_kernel NormedTransportAtlas.one_mem_loopHolonomySet
assert_pure_kernel NormedTransportAtlas.transport_reverse_heq
assert_pure_kernel NormedTransportAtlas.PathChain.eval_append
assert_pure_kernel NormedTransportAtlas.PathChain.eval_rmul
assert_pure_kernel NormedTransportAtlas.PathChain.eval_reverse
assert_pure_kernel NormedTransportAtlas.coord_chain_eval
assert_pure_kernel NormedTransportAtlas.chainHol_append
assert_pure_kernel NormedTransportAtlas.chainHol_nil
assert_pure_kernel NormedTransportAtlas.chainHol_reverse
assert_pure_kernel NormedTransportAtlas.holonomySubgroup
assert_pure_kernel NormedTransportAtlas.chartTransport_mem_holonomySubgroup
assert_pure_kernel NormedTransportAtlas.loopHolonomySet_subset_holonomySubgroup
assert_pure_kernel QuaternionRectangleAtlas.transport_seg
assert_pure_kernel QuaternionRectangleAtlas.rect_hol
assert_pure_kernel QuaternionRectangleAtlas.holonomy_nontrivial
assert_pure_kernel FourDimHolonomyExample.one_mem_4d
assert_pure_kernel FourDimHolonomyExample.transport_rmul_4d
assert_pure_kernel FourDimHolonomyExample.mid_mem
assert_pure_kernel FourDimHolonomyExample.coord_val
assert_pure_kernel FourDimHolonomyExample.lmul_chart_dependent

assert_pure_kernel BaseIntervalPath.const_pos
assert_pure_kernel NormedTransportAtlas.coord_cast
assert_pure_kernel NormedTransportAtlas.rmul_cast
assert_pure_kernel NormedTransportAtlas.mem_holonomySubgroup
assert_pure_kernel QuaternionRectangleAtlas.A_apply
assert_pure_kernel QuaternionRectangleAtlas.form_eq
assert_pure_kernel QuaternionRectangleAtlas.coord_val
assert_pure_kernel QuaternionRectangleAtlas.coord_symm_val
assert_pure_kernel QuaternionRectangleAtlas.seg_start
assert_pure_kernel QuaternionRectangleAtlas.seg_end
assert_pure_kernel QuaternionRectangleAtlas.rect
assert_pure_kernel FourDimHolonomyExample.coord_symm_val

end PhysProof.UnitaryBundleLift
