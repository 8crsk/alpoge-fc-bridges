import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `EffectiveRoth`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `EffectiveRothNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace EffectiveRoth

namespace ExplicitBounds.RothTheorem

def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

end ExplicitBounds.RothTheorem

def Statement : Prop :=
  ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold

end EffectiveRoth

-- ===================== sanity suite =====================

namespace EffectiveRothNV

open EffectiveRoth EffectiveRoth.ExplicitBounds.RothTheorem Polynomial

/-- The test polynomial `X ^ 2 - 2`. -/
noncomputable def f₀ : ℤ[X] := X ^ 2 - C 2

theorem f₀_natDegree : f₀.natDegree = 2 := natDegree_X_pow_sub_C

theorem no_rat_sqrt_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have h : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  have habs : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, h]
  rcases abs_choice (q : ℝ) with h1 | h1
  · exact irrational_sqrt_two ⟨q, by rw [← habs, h1]⟩
  · exact irrational_sqrt_two ⟨-q, by rw [← habs, h1]; push_cast; ring⟩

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

/-- For every real `t` there is a positive integer `y` with `t ≤ log y`. -/
theorem exists_log_ge (t : ℝ) : ∃ y : ℤ, 0 < y ∧ t ≤ Real.log y := by
  refine ⟨⌈Real.exp t⌉₊ + 1, by positivity, ?_⟩
  have h1 : Real.exp t ≤ ((⌈Real.exp t⌉₊ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (Real.exp t)]
  calc t = Real.log (Real.exp t) := (Real.log_exp t).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos t) h1

/-- Hypotheses satisfiable: for every `n` there are data meeting all hypotheses of
`rpow_lt_abs_sub_of_rothExplicitThreshold` (with `f = X^2 - 2`, `α = √2`, `x = 1`). -/
theorem hyps_satisfiable (n : ℕ) : ∃ y : ℤ, 0 < y ∧
    (rothExplicitThreshold f₀.natDegree n * (1 + Real.log (∑ i ∈ f₀.support, |(f₀.coeff i : ℝ)|)) ≤
      Real.log y) :=
  let ⟨y, hy, hl⟩ := exists_log_ge _
  ⟨y, hy, hl⟩

/-- Teeth: the conclusion fails at `x = y = 1` (`|√2 - 1| < 1`), so the height threshold is
essential and the conclusion is not automatic. -/
theorem conclusion_fails_small (n : ℕ) :
    ¬ ((1 : ℤ) : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |Real.sqrt 2 - ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)| := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  push_cast
  rw [Real.one_rpow, div_one, abs_of_pos (by linarith)]
  linarith

/-- The threshold is positive, so the hypothesis `hC` excludes `y = 1` (consistency check). -/
theorem threshold_pos (e n : ℕ) : 0 < rothExplicitThreshold e n := by
  unfold rothExplicitThreshold; positivity

end EffectiveRothNV

#print axioms EffectiveRothNV.f₀_natDegree
#print axioms EffectiveRothNV.no_rat_sqrt_two
#print axioms EffectiveRothNV.f₀_irreducible
#print axioms EffectiveRothNV.f₀_root
#print axioms EffectiveRothNV.exists_log_ge
#print axioms EffectiveRothNV.hyps_satisfiable
#print axioms EffectiveRothNV.conclusion_fails_small
#print axioms EffectiveRothNV.threshold_pos
