import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `AbcInequalityRationals`

Verbatim copy of the definitions (the sorry'd `theorem statement` is dropped), followed by
sanity lemmas in namespace `AbcInequalityRationalsNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

namespace AbcInequalityRationalsNV

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- The exponent `1 / (n + 1)` is elaborated as real division (not truncated `ℕ` division,
which would give `ε = 0` and make the statement false). -/
theorem abcInequality_unfold :
    AbcInequality ↔ ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) ((tower 3 (12 * n + 90) : ℕ) : ℝ) :=
  Iff.rfl

/-- Definition-equivalence: `naturalRadical` is Mathlib's `UniqueFactorizationMonoid.radical`. -/
theorem naturalRadical_eq_radical (m : ℕ) : naturalRadical m = UniqueFactorizationMonoid.radical m :=
  Nat.radical_eq_prod_primeFactors.symm

theorem naturalRadical_12 : naturalRadical 12 = 6 := by
  rw [naturalRadical, show (12 : ℕ).primeFactors = {2, 3} by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl]
  rfl

theorem naturalRadical_72 : naturalRadical (1 * 8 * 9) = 6 := by
  rw [naturalRadical, show (1 * 8 * 9 : ℕ).primeFactors = {2, 3} by
    rw [show (1 * 8 * 9 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl]
  rfl

theorem tower_one (x : ℕ) : tower 1 x = 2 ^ x := rfl

theorem tower_three (x : ℕ) : tower 3 x = 2 ^ 2 ^ 2 ^ x := rfl

/-- The hypotheses of `NaturalInequalityAt` are satisfiable: the abc triple `(1, 8, 9)`. -/
theorem hyps_satisfiable : 0 < (1 : ℕ) ∧ 0 < (8 : ℕ) ∧ (1 : ℕ).Coprime 8 ∧ 1 + 8 = (9 : ℕ) := by
  decide

/-- Teeth: with `ε = 0, K = 1` the inequality is false (the triple `(1, 8, 9)` has `9 > rad 72 = 6`).
So `NaturalInequalityAt` is not trivially true. -/
theorem not_naturalInequalityAt_zero_one : ¬ NaturalInequalityAt 0 1 := by
  intro h
  have := h 1 8 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [naturalRadical_72] at this
  norm_num at this

/-- Teeth: for every `ε`, the constant `K = 0` fails. -/
theorem not_naturalInequalityAt_K_zero (ε : ℝ) : ¬ NaturalInequalityAt ε 0 := by
  intro h
  have := h 1 8 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
  norm_num at this

/-- Monotonicity in `K`. -/
theorem naturalInequalityAt_mono {ε K K' : ℝ} (hK : K ≤ K') (h : NaturalInequalityAt ε K) :
    NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  gcongr

/-- The `n = 0` instance of the statement is a concrete abc inequality with `ε = 1`. -/
theorem statement_zero (h : Statement) :
    NaturalInequalityAt 1 ((tower 3 90 : ℕ) : ℝ) := by
  simpa only [Nat.cast_zero, zero_add, div_one, mul_zero] using h 0

end AbcInequalityRationalsNV

#print axioms AbcInequalityRationalsNV.abcInequality_unfold
#print axioms AbcInequalityRationalsNV.naturalRadical_eq_radical
#print axioms AbcInequalityRationalsNV.naturalRadical_12
#print axioms AbcInequalityRationalsNV.naturalRadical_72
#print axioms AbcInequalityRationalsNV.tower_one
#print axioms AbcInequalityRationalsNV.tower_three
#print axioms AbcInequalityRationalsNV.hyps_satisfiable
#print axioms AbcInequalityRationalsNV.not_naturalInequalityAt_zero_one
#print axioms AbcInequalityRationalsNV.not_naturalInequalityAt_K_zero
#print axioms AbcInequalityRationalsNV.naturalInequalityAt_mono
#print axioms AbcInequalityRationalsNV.statement_zero
