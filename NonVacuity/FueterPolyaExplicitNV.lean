import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `FueterPolyaExplicit`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

end FueterPolyaExplicit

namespace FueterPolyaExplicitNV

open FueterPolyaExplicit FueterPolyaExplicit.Arithmetic.Deduction.RationalValues

/-- The threshold is the 6-fold exponential tower over 421. -/
theorem threshold_eq : (fun x : ℕ => 2 ^ x)^[6] 421 = 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ 421 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

/-- The hypotheses are satisfiable: there are odd exponents above the threshold. -/
theorem hyps_satisfiable (z : ℕ) : ∃ n : ℕ, Odd n ∧ (fun x : ℕ => 2 ^ x)^[6] z ≤ n :=
  ⟨2 * (fun x : ℕ => 2 ^ x)^[6] z + 1, odd_two_mul_add_one _, by omega⟩

/-- Teeth: for `n = 1` the map is not injective (`3 + 0 = 0 + 3 * 1`), so the size threshold matters. -/
theorem not_injective_one : ¬ Function.Injective fun p : ℚ × ℚ => p.1 ^ 1 + 3 * p.2 ^ 1 := by
  intro h
  have := @h (3, 0) (0, 1) (by norm_num)
  simp [Prod.ext_iff] at this

/-- Teeth: for even `n` the map is not injective (`(1,0)` and `(-1,0)`), so `Odd n` is needed. -/
theorem not_injective_even (n : ℕ) (hn : Even n) :
    ¬ Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n := by
  intro h
  have := @h (1, 0) (-1, 0) (by simp [hn.neg_pow])
  simp [Prod.ext_iff] at this
  norm_num at this

/-- Hence `InjectiveFrom` with the odd-restriction dropped and threshold `0` would be false; the
actual predicate is a genuine constraint (it is not implied by `True`). -/
theorem injectiveFrom_nontrivial_shape :
    ¬ (∀ n : ℕ, (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n) := by
  intro h
  have h5 : (fun x : ℕ => 2 ^ x)^[5] 421 ≠ 0 := by
    rw [Function.iterate_succ_apply']; positivity
  have he : Even ((fun x : ℕ => 2 ^ x)^[6] 421) := by
    rw [Function.iterate_succ_apply']
    exact (Nat.even_pow' h5).2 even_two
  exact not_injective_even _ he (h _ (le_refl _))

end FueterPolyaExplicitNV

#print axioms FueterPolyaExplicitNV.threshold_eq
#print axioms FueterPolyaExplicitNV.hyps_satisfiable
#print axioms FueterPolyaExplicitNV.not_injective_one
#print axioms FueterPolyaExplicitNV.not_injective_even
#print axioms FueterPolyaExplicitNV.injectiveFrom_nontrivial_shape
