import PhysProof.Foundations.AlgorithmicInfo.KolmogorovComplexity
import PhysProof.Foundations.ItFromBit.GapDetector
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Set.Nat
import PhysProof.Linter

/-! Martin-Löf randomness — ML tests, MLRandom and EffectiveMLRandom. -/

namespace PhysProof

abbrev InfSequence := ℕ → Bool

def seqPrefix (s : InfSequence) (n : ℕ) : List Bool :=
  (List.range n).map s

def prefixesAt (S : Set InfSequence) (n : ℕ) : Set (List Bool) :=
  { w : List Bool | w.length = n ∧ ∃ s ∈ S, seqPrefix s n = w }

theorem bool_lists_length_sub_range (n : ℕ) :
    { w : List Bool | w.length = n } ⊆
      Set.range (fun (f : Fin n → Bool) => List.ofFn f) := by
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  simp only [Set.mem_range]
  exact ⟨fun i => w.get (i.cast hw.symm), by
    apply List.ext_getElem
    · simp [List.length_ofFn, hw]
    · intro i h1 h2; simp [List.getElem_ofFn]⟩

theorem bool_lists_length_finite (n : ℕ) :
    { w : List Bool | w.length = n }.Finite :=
  Set.Finite.subset (Set.finite_range _) (bool_lists_length_sub_range n)

theorem seqPrefix_length (s : InfSequence) (n : ℕ) :
    (seqPrefix s n).length = n := by
  simp [seqPrefix, List.length_map, List.length_range]

theorem seqPrefix_mem_prefixesAt {S : Set InfSequence}
    {s : InfSequence} (hs : s ∈ S) (n : ℕ) :
    seqPrefix s n ∈ prefixesAt S n :=
  ⟨seqPrefix_length s n, s, hs, rfl⟩

theorem prefixesAt_sub_length (S : Set InfSequence) (n : ℕ) :
    prefixesAt S n ⊆ { w : List Bool | w.length = n } := by
  intro w ⟨hlen, _⟩; exact hlen

theorem prefixesAt_finite (S : Set InfSequence) (n : ℕ) :
    (prefixesAt S n).Finite :=
  Set.Finite.subset (bool_lists_length_finite n) (prefixesAt_sub_length S n)

structure MLTest where
  level : ℕ → Set InfSequence
  nested : ∀ m, level (m + 1) ⊆ level m
  coverBound : ∀ (m n : ℕ), m ≤ n →
    (prefixesAt (level m) n).ncard ≤ 2 ^ (n - m)

def passes_test (s : InfSequence) (T : MLTest) : Prop :=
  ∃ n, s ∉ T.level n

def fails_test (s : InfSequence) (T : MLTest) : Prop :=
  ∀ n, s ∈ T.level n

def MLRandom (s : InfSequence) : Prop :=
  ∀ T : MLTest, passes_test s T

noncomputable def singletonTest (s : InfSequence) : MLTest where
  level _ := {s}
  nested _ _ h := h
  coverBound _ n _ := by
    have hsub : prefixesAt {s} n ⊆ {seqPrefix s n} := by
      intro w hw
      obtain ⟨_, s', hs', rfl⟩ := hw
      simp only [Set.mem_singleton_iff] at hs' ⊢
      rw [hs']
    calc (prefixesAt {s} n).ncard
        ≤ ({seqPrefix s n} : Set (List Bool)).ncard :=
          Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton _
      _ ≤ 2 ^ _ := Nat.one_le_two_pow

theorem mlrandom_false (s : InfSequence) : ¬ MLRandom s := by
  intro h
  have := h (singletonTest s)
  obtain ⟨m, hm⟩ := this
  exact hm rfl

def encodeBoolListAsBytes (xs : List Bool) : List UInt8 :=
  xs.map (fun b => if b then 1 else 0)

private theorem bool_to_uint8_injective :
    Function.Injective (fun b : Bool => if b then (1 : UInt8) else 0) := by
  intro a b h; cases a <;> cases b <;> simp_all

theorem encodeBoolListAsBytes_injective : Function.Injective encodeBoolListAsBytes :=
  fun _ _ h => (List.map_injective_iff.mpr bool_to_uint8_injective) h

noncomputable def K_bits (U : UniversalInterpreter) (xs : List Bool) : ℕ :=
  kolmogorovComplexity U (encodeBoolListAsBytes xs)

theorem K_bits_eq_of_producible (U : UniversalInterpreter)
    (w₁ w₂ : List Bool)
    (h₁ : ∃ p, U.eval p = some (encodeBoolListAsBytes w₁))
    (h₂ : ∃ p, U.eval p = some (encodeBoolListAsBytes w₂))
    (heq : K_bits U w₁ = K_bits U w₂) :
    w₁ = w₂ := by
  unfold K_bits kolmogorovComplexity at heq
  rw [dif_pos h₁, dif_pos h₂] at heq
  have spec₁ := Nat.find_spec h₁
  have spec₂ := Nat.find_spec h₂
  rw [heq] at spec₁
  exact encodeBoolListAsBytes_injective
    (Option.some_injective _ (spec₁.symm.trans spec₂))

def UniversalInterpreter.IsUniversal (U : UniversalInterpreter) : Prop :=
  ∀ x : List UInt8, ∃ p, U.eval p = some x

theorem K_bits_injective_of_universal (U : UniversalInterpreter)
    (hU : U.IsUniversal)
    (w₁ w₂ : List Bool) (heq : K_bits U w₁ = K_bits U w₂) :
    w₁ = w₂ :=
  K_bits_eq_of_producible U w₁ w₂
    (hU (encodeBoolListAsBytes w₁)) (hU (encodeBoolListAsBytes w₂)) heq

theorem compressible_at_length_bounded (U : UniversalInterpreter)
    (hU : U.IsUniversal)
    (n c : ℕ) :
    { w : List Bool | w.length = n ∧ K_bits U w < c }.ncard ≤ c := by
  calc { w : List Bool | w.length = n ∧ K_bits U w < c }.ncard
      ≤ (Set.Iio c).ncard := by
        apply Set.ncard_le_ncard_of_injOn (f := fun w => K_bits U w)
        · intro w ⟨_, hw⟩; exact hw
        · intro w₁ ⟨_, _⟩ w₂ ⟨_, _⟩ heq
          exact K_bits_injective_of_universal U hU w₁ w₂ heq
      _ = c := Set.ncard_Iio_nat c

theorem compressible_at_length_bounded_pow (U : UniversalInterpreter)
    (hU : U.IsUniversal)
    (n c : ℕ) :
    { w : List Bool | w.length = n ∧ K_bits U w < c }.ncard ≤ 2 ^ c :=
  (compressible_at_length_bounded U hU n c).trans Nat.lt_two_pow_self.le

def compressibleAtLength (U : UniversalInterpreter) (m n : ℕ) :
    Set (List Bool) :=
  { w : List Bool | w.length = n ∧ K_bits U w + m < n }

theorem compressibleAtLength_eq (U : UniversalInterpreter)
    (m n : ℕ) (hmn : m ≤ n) :
    compressibleAtLength U m n =
      { w : List Bool | w.length = n ∧ K_bits U w < n - m } := by
  ext w
  simp only [compressibleAtLength, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlen, hK⟩; exact ⟨hlen, by omega⟩
  · rintro ⟨hlen, hK⟩; exact ⟨hlen, by omega⟩

theorem kraft_counting_restricted (U : UniversalInterpreter)
    (hU : U.IsUniversal) (m n : ℕ) (hmn : m ≤ n) :
    (compressibleAtLength U m n).ncard ≤ 2 ^ (n - m) := by
  rw [compressibleAtLength_eq U m n hmn]
  exact compressible_at_length_bounded_pow U hU n (n - m)

noncomputable def isIncompressible (U : UniversalInterpreter)
    (s : InfSequence) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ,
    n ≤ K_bits U (seqPrefix s n) + c

noncomputable def compressibilityLevel (U : UniversalInterpreter)
    (m : ℕ) : Set InfSequence :=
  { s | ∃ n : ℕ, m ≤ n ∧ K_bits U (seqPrefix s n) + m < n }

theorem compressibilityLevel_nested (U : UniversalInterpreter) (m : ℕ) :
    compressibilityLevel U (m + 1) ⊆ compressibilityLevel U m := by
  intro s ⟨n, hmn, hK⟩
  exact ⟨n, Nat.le_of_succ_le hmn, by omega⟩

def extendWithFalse (w : List Bool) : InfSequence :=
  fun i => if h : i < w.length then w.get ⟨i, h⟩ else false

theorem seqPrefix_extendWithFalse (w : List Bool) :
    seqPrefix (extendWithFalse w) w.length = w := by
  apply List.ext_getElem
  · simp [seqPrefix, List.length_map, List.length_range]
  · intro i hi₁ hi₂
    simp only [seqPrefix, List.getElem_map, extendWithFalse]
    rw [List.getElem_range]
    simp [hi₂]

theorem compressibleAtLength_subset_prefixesAt
    (U : UniversalInterpreter) (m n : ℕ) (hmn : m ≤ n) :
    compressibleAtLength U m n ⊆
      prefixesAt (compressibilityLevel U m) n := by
  intro w ⟨hlen, hK⟩
  refine ⟨hlen, extendWithFalse w, ?_, ?_⟩
  ·
    refine ⟨n, hmn, ?_⟩
    have : seqPrefix (extendWithFalse w) n = w := by
      rw [show n = w.length from hlen.symm, seqPrefix_extendWithFalse]
    rw [this]
    exact hK
  ·
    rw [← hlen, seqPrefix_extendWithFalse]

theorem test_singleton_prefix (T : MLTest) (m : ℕ) :
    (prefixesAt (T.level m) m).ncard ≤ 1 := by
  have h := T.coverBound m m (le_refl m)
  simp only [Nat.sub_self] at h
  exact h

theorem test_prefix_unique (T : MLTest) (m : ℕ)
    (s₁ s₂ : InfSequence) (h₁ : s₁ ∈ T.level m)
    (h₂ : s₂ ∈ T.level m) :
    seqPrefix s₁ m = seqPrefix s₂ m := by
  have hmem₁ := seqPrefix_mem_prefixesAt h₁ m
  have hmem₂ := seqPrefix_mem_prefixesAt h₂ m
  have hle := test_singleton_prefix T m
  exact (Set.ncard_le_one_iff
    (prefixesAt_finite (T.level m) m)).mp hle hmem₁ hmem₂

theorem test_failure_prefix_bound (T : MLTest)
    (s : InfSequence) (hfail : ∀ m, s ∈ T.level m)
    (m n : ℕ) (hmn : m ≤ n) :
    seqPrefix s n ∈ prefixesAt (T.level m) n ∧
    (prefixesAt (T.level m) n).ncard ≤ 2 ^ (n - m) :=
  ⟨seqPrefix_mem_prefixesAt (hfail m) n, T.coverBound m n hmn⟩

theorem mlrandom_implies_incompressible (U : UniversalInterpreter)
    (s : InfSequence) (hrand : MLRandom s) :
    isIncompressible U s :=
  absurd hrand (mlrandom_false s)

structure EffectiveMLTest (U : UniversalInterpreter) extends MLTest where
  codeBound : ℕ
  codeBound_spec : ∀ (m : ℕ) (w : List Bool),
    w ∈ prefixesAt (toMLTest.level m) m → K_bits U w ≤ codeBound

noncomputable def EffectiveMLRandom (U : UniversalInterpreter)
    (s : InfSequence) : Prop :=
  ∀ T : EffectiveMLTest U, passes_test s T.toMLTest

theorem MLRandom_implies_EffectiveMLRandom (U : UniversalInterpreter)
    (s : InfSequence) (h : MLRandom s) : EffectiveMLRandom U s :=
  fun T => h T.toMLTest

theorem effective_test_failure_gives_K_bound
    (U : UniversalInterpreter) (T : EffectiveMLTest U)
    (s : InfSequence) (hfail : ∀ m, s ∈ T.toMLTest.level m) :
    ∀ m, K_bits U (seqPrefix s m) ≤ T.codeBound := by
  intro m
  exact T.codeBound_spec m (seqPrefix s m) (seqPrefix_mem_prefixesAt (hfail m) m)

theorem incompressible_implies_effective_random
    (U : UniversalInterpreter) (s : InfSequence)
    (hinc : isIncompressible U s) : EffectiveMLRandom U s := by
  intro T
  by_contra hfail
  unfold passes_test at hfail
  push_neg at hfail
  obtain ⟨c, hc⟩ := hinc
  have hK_bound := effective_test_failure_gives_K_bound U T s hfail
  have h_spec := hc (T.codeBound + c + 1)
  have h_bound := hK_bound (T.codeBound + c + 1)
  omega

theorem spectral_gap_is_compressible (U : UniversalInterpreter) :
    ∃ c : ℕ, ∀ spec : FiniteSpectrum, K_bits U [hasGap spec] ≤ c := by
  refine ⟨max (K_bits U [true]) (K_bits U [false]), fun spec => ?_⟩
  cases hasGap spec
  · exact le_max_right _ _
  · exact le_max_left _ _

end PhysProof
