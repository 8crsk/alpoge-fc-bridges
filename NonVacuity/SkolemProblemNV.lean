import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `SkolemProblem`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `SkolemProblemNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace SkolemProblem

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

def skolemBound_explicit : Prop := SkolemBound skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def positivityDecision : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

end Arithmetic.Roth.Subspace

def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit

end SkolemProblem

-- ===================== sanity suite =====================

namespace SkolemProblemNV

open SkolemProblem SkolemProblem.Arithmetic.Roth.Subspace Polynomial

/-! ### Custom recurrence definitions evaluate as intended -/

/-- `recSeq 2 ![1,1] ![0,1]` is the Fibonacci sequence (`u (k+2) = c₀ u (k+1) + c₁ u k`). -/
theorem recSeq_fib :
    (List.range 8).map (recSeq 2 ![1, 1] ![0, 1]) = [0, 1, 1, 2, 3, 5, 8, 13] := by
  decide

/-- The list version agrees on the Fibonacci example. -/
theorem recSeqList_fib : (List.range 8).map (recSeqList [1, 1] [0, 1]) = [0, 1, 1, 2, 3, 5, 8, 13] := by
  decide

/-- The positivity-side list recurrence (opposite coefficient convention) is also Fibonacci here. -/
theorem listRecurrence_fib :
    (List.range 8).map (listRecurrence [1, 1] [0, 1]) = [0, 1, 1, 2, 3, 5, 8, 13] := by
  decide

/-- Convention check: in `recSeq` the coefficient `c 0` multiplies the most recent term. With
`c = ![2, 0]` we get `1, 2, 4, 8`. -/
theorem recSeq_convention : (List.range 4).map (recSeq 2 ![2, 0] ![1, 2]) = [1, 2, 4, 8] := by
  decide

/-- A recurrence with a non-initial zero: `u (k+2) = u (k+1) - u k`, `u = 1, 1, 0, -1, -1, 0, ...`. -/
theorem recSeq_zero_example :
    (List.range 6).map (recSeq 2 ![1, -1] ![1, 1]) = [1, 1, 0, -1, -1, 0] := by
  decide

/-! ### Hypotheses satisfiable, and the bounds have teeth -/

/-- The hypotheses of `SkolemBound` (with `N = 2, M = 1`) are satisfiable, with a zero at `k = 2`. -/
theorem skolemBound_hyps :
    (∀ i, |(![1, -1] : Fin 2 → ℤ) i| ≤ (1 : ℕ)) ∧ (∀ i, |(![1, 1] : Fin 2 → ℤ) i| ≤ (1 : ℕ)) ∧
      ∃ k, recSeq 2 ![1, -1] ![1, 1] k = 0 := by
  refine ⟨?_, ?_, 2, by decide⟩ <;> intro i <;> fin_cases i <;> simp

/-- Teeth: `SkolemBound` with the bound `B = 1` is false. -/
theorem not_skolemBound_one : ¬ SkolemBound fun _ _ => 1 := by
  intro h
  obtain ⟨hc, hu, hz⟩ := skolemBound_hyps
  obtain ⟨k, hk, hk0⟩ := h 2 1 _ _ hc hu hz
  interval_cases k <;> revert hk0 <;> decide

/-- The explicit Skolem bound is at least `N` (so it covers e.g. the zero at `k = 2` above). -/
theorem le_skolemExplicit (N M : ℕ) : N ≤ skolemExplicit N M := by
  unfold skolemExplicit
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N := Nat.factorial_pos _

/-- `IsSimpleRecurrence` is satisfiable: `u m = 2 ^ m`, `a = ![2]`, `H = 2`. -/
theorem isSimpleRecurrence_pow_two : IsSimpleRecurrence 1 2 ![2] fun m => 2 ^ m := by
  have hP : recurrenceCharPoly (![2] : Fin 1 → ℤ) = X - C 2 := by
    rw [recurrenceCharPoly, Fin.sum_univ_one]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m; simp [pow_succ]; ring
  · rw [hP]; exact separable_X_sub_C
  · rw [hP]; simp
  · intro i; fin_cases i; simp
  · intro i hi; interval_cases i; simp

/-- The alternating sequence `u m = (-1) ^ m` is a simple recurrence with `H = 1`. -/
theorem isSimpleRecurrence_alt : IsSimpleRecurrence 1 1 ![-1] fun m => (-1) ^ m := by
  have hP : recurrenceCharPoly (![-1] : Fin 1 → ℤ) = X - C (-1) := by
    rw [recurrenceCharPoly, Fin.sum_univ_one]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m; simp [pow_succ]
  · rw [hP]; exact separable_X_sub_C
  · rw [hP]; simp
  · intro i; fin_cases i; simp
  · intro i hi; interval_cases i; simp

/-- Teeth: `PositivityFiniteWith` with the threshold `0` is false. -/
theorem not_positivityFiniteWith_zero : ¬ PositivityFiniteWith fun _ _ => 0 := by
  intro h
  have := h 1 1 ![-1] (fun m => (-1) ^ m) isSimpleRecurrence_alt
    (fun m hm => by interval_cases m; simp) 1
  norm_num at this

/-- The hypotheses of `PositivityThresholdWith` are satisfiable (`2 ^ m` is eventually nonnegative). -/
theorem positivityThreshold_hyps :
    IsSimpleRecurrence 1 2 ![2] (fun m => 2 ^ m) ∧ ∀ᶠ m in Filter.atTop, (0 : ℤ) ≤ 2 ^ m :=
  ⟨isSimpleRecurrence_pow_two, Filter.Eventually.of_forall fun m => by positivity⟩

end SkolemProblemNV

#print axioms SkolemProblemNV.recSeq_fib
#print axioms SkolemProblemNV.recSeqList_fib
#print axioms SkolemProblemNV.listRecurrence_fib
#print axioms SkolemProblemNV.recSeq_convention
#print axioms SkolemProblemNV.recSeq_zero_example
#print axioms SkolemProblemNV.skolemBound_hyps
#print axioms SkolemProblemNV.not_skolemBound_one
#print axioms SkolemProblemNV.le_skolemExplicit
#print axioms SkolemProblemNV.skolemPeriod_pos
#print axioms SkolemProblemNV.isSimpleRecurrence_pow_two
#print axioms SkolemProblemNV.isSimpleRecurrence_alt
#print axioms SkolemProblemNV.not_positivityFiniteWith_zero
#print axioms SkolemProblemNV.positivityThreshold_hyps
