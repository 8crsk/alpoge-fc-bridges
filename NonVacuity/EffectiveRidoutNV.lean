import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `EffectiveRidout`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `EffectiveRidoutNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace EffectiveRidout

noncomputable section

namespace Arithmetic.Roth

open MvPolynomial

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

end Arithmetic.Roth

end

noncomputable section

namespace Arithmetic.Roth

open MvPolynomial

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

end Arithmetic.Roth

end

namespace Arithmetic.Roth

def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit

end Arithmetic.Roth

def Statement : Prop :=
  Arithmetic.Roth.ridoutWith_explicit

end EffectiveRidout

-- ===================== sanity suite =====================

namespace EffectiveRidoutNV

open EffectiveRidout EffectiveRidout.Arithmetic.Roth Polynomial

noncomputable def f₀ : ℤ[X] := X ^ 2 - C 2

theorem no_rat_sqrt_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have h : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  have habs : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, h]
  rcases abs_choice (q : ℝ) with h1 | h1
  · exact irrational_sqrt_two ⟨q, by rw [← habs, h1]⟩
  · exact irrational_sqrt_two ⟨-q, by rw [← habs, h1]; push_cast; ring⟩

theorem f₀_natDegree : f₀.natDegree = 2 := natDegree_X_pow_sub_C

theorem f₀_irreducible : Irreducible (f₀.map (Int.castRingHom ℚ)) := by
  have hmap : f₀.map (Int.castRingHom ℚ) = X ^ 2 - C 2 := by
    simp only [f₀, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]; norm_num
  · intro q hq
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
    exact no_rat_sqrt_two q hq

theorem f₀_root : Polynomial.aeval (Real.sqrt 2) f₀ = 0 := by
  rw [f₀, map_sub, map_pow, aeval_X, aeval_C]
  norm_num

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Teeth: `RidoutBound 2 ε 0` is false for every `ε` (take `f = X^2-2, α = √2, S = ∅, x = y = 1`).
So the constant `C` is doing real work. -/
theorem not_ridoutBound_zero (ε : ℝ) : ¬ RidoutBound 2 ε 0 := by
  intro h
  have := h f₀ f₀_natDegree f₀_irreducible (Real.sqrt 2) f₀_root ∅ (by simp) 1 1 one_ne_zero
    one_pos isCoprime_one_left (by simp)
  simp only [Int.cast_one, Real.one_rpow, div_one, Finset.prod_empty, mul_one] at this
  rw [abs_of_pos (by linarith [one_lt_sqrt_two])] at this
  linarith [sqrt_two_lt_two]

/-- For every real `t` there is a positive integer `y` with `t ≤ log y`. -/
theorem exists_log_ge (t : ℝ) : ∃ y : ℤ, 0 < y ∧ t ≤ Real.log y := by
  refine ⟨⌈Real.exp t⌉₊ + 1, by positivity, ?_⟩
  have h1 : Real.exp t ≤ ((⌈Real.exp t⌉₊ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (Real.exp t)]
  calc t = Real.log (Real.exp t) := (Real.log_exp t).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos t) h1

/-- Hypotheses satisfiable for the actual explicit constant: for all `d t` and any finite set of
primes `S`, some `y > 0` (coprime to `x = 1`) meets the height hypothesis. -/
theorem hyps_satisfiable (d t : ℕ) (f : ℤ[X]) (S : Finset ℕ) : ∃ y : ℤ, 0 < y ∧ IsCoprime (1 : ℤ) y ∧
    (ridoutExplicit d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y :=
  let ⟨y, hy, hl⟩ := exists_log_ge _
  ⟨y, hy, isCoprime_one_left, hl⟩

/-- Elaboration check: the exponent is the real number `1 / (t + 1)`. -/
theorem ridoutWith_unfold (C : ℕ → ℕ → ℕ) :
    RidoutWith C ↔ ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t) := Iff.rfl

end EffectiveRidoutNV

#print axioms EffectiveRidoutNV.no_rat_sqrt_two
#print axioms EffectiveRidoutNV.f₀_natDegree
#print axioms EffectiveRidoutNV.f₀_irreducible
#print axioms EffectiveRidoutNV.f₀_root
#print axioms EffectiveRidoutNV.not_ridoutBound_zero
#print axioms EffectiveRidoutNV.exists_log_ge
#print axioms EffectiveRidoutNV.hyps_satisfiable
#print axioms EffectiveRidoutNV.ridoutWith_unfold
