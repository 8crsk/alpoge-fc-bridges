import Mathlib

/-!
# Bridge: Alpöge's `AbcInequalityRationals.Statement` implies the four variants of `Erdos936`

* `FC.Nat`: copies of `Nat.Full` and `Nat.Powerful` from
  FormalConjecturesForMathlib/Data/Nat/Full.lean (formal-conjectures @ dafc97c4). Mathlib d13f23b7
  has neither name; the copies live in `FC.Nat` and are exported into `Nat` (`export`, a pure name
  alias) so that FC's dot notation `(2).Full` and `(a n).Powerful` elaborates verbatim to the FC
  copies (the `#print`s at the end of the file show the elaborated constants).
* `FC.Erdos936`: copies of `Erdos936.EventuallyNotPowerful` and of the statements of
  `erdos_936.variants.two_pow_add_one`, `two_pow_sub_one`, `factorial_add_one`,
  `factorial_sub_one` from FormalConjectures/ErdosProblems/936.lean (each sorry'd theorem turned
  into a `def … : Prop`). As in FC, `open Filter Nat` is issued at the top level, which is what
  makes the `·!` factorial notation available.
* `AbcInequalityRationals`: copy of the definitions and `Statement` from
  statements_only/AbcInequalityRationals.lean.

Proof idea. A nonzero powerful `x` has `rad(x)^2 ≤ x`. With `ε = 1/2` (the case `n = 1` of Alpöge's
statement, squared: `c^2 ≤ T · rad(abc)^3`), any coprime `a + b = c` with `rad(abc)^2 ≤ M c`
has `c ≤ T^2 M^3`. Apply it to `X + 1 = X + 1` (if `X + 1` is powerful) and to `(X - 1) + 1 = X`
(if `X - 1` is powerful), where `rad X ≤ R`: in both cases `X ≤ T^2 R^6`. For `X = 2^n` take
`R = 2`, for `X = n!` take `R = 4^n`; then `2^n ≤ 64 T^2` and `n! ≤ T^2 4096^n` both fail for
large `n`. The tower constant is never unfolded.
-/

namespace FC.Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end FC.Nat

namespace Nat
export FC.Nat (Full)
end Nat

namespace FC.Nat

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end FC.Nat

namespace Nat
export FC.Nat (Powerful)
end Nat

section

open Filter Nat

namespace FC.Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
def erdos_936_variants_two_pow_add_one_statement : Prop :=
   EventuallyNotPowerful (2 ^ · + 1)

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
def erdos_936_variants_two_pow_sub_one_statement : Prop :=
   EventuallyNotPowerful (2 ^ · - 1)

/-- Is $n! + 1$ powerful for finitely many $n$? -/
def erdos_936_variants_factorial_add_one_statement : Prop :=
   EventuallyNotPowerful (·! + 1)

/-- Is $n! - 1$ powerful for finitely many $n$? -/
def erdos_936_variants_factorial_sub_one_statement : Prop :=
   EventuallyNotPowerful (·! - 1)

end FC.Erdos936

end

section AlpogeCopy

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

end AlpogeCopy

namespace Erdos936Bridge

open Filter
open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- Alpöge's statement at level `n` (`ε = 1/(n+1)`), raised to the power `n + 1`, in natural
numbers, with the constant `tower 3 (12 n + 90)` hidden behind an existential. -/
theorem abc_pow (h : AbcInequalityRationals.Statement) (n : ℕ) :
    ∃ T : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ^ (n + 1) ≤ T * naturalRadical (a * b * c) ^ (n + 2) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K : ℝ) := ⟨_, h n⟩
  refine ⟨K ^ (n + 1), ?_⟩
  intro a b c ha hb hab habc
  have h1 := hK a b c ha hb hab habc
  set r : ℝ := (naturalRadical (a * b * c) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have h4 : (r ^ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) ^ (n + 1) = r ^ (n + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : (c : ℝ) ^ (n + 1) ≤ ((K : ℝ) * r ^ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) ^ (n + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
  rw [mul_pow, h4] at h2
  have h3 : ((c ^ (n + 1) : ℕ) : ℝ) ≤
      ((K ^ (n + 1) * naturalRadical (a * b * c) ^ (n + 2) : ℕ) : ℝ) := by
    push_cast; rw [← hr]; exact h2
  exact_mod_cast h3

/-- Alpöge at `ε = 1/2` in the form: if `rad(abc)^2 ≤ M c` then `c ≤ T^2 M^3`. -/
theorem abc_sq (h : AbcInequalityRationals.Statement) :
    ∃ T : ℕ, ∀ a b c M : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      naturalRadical (a * b * c) ^ 2 ≤ M * c → c ≤ T ^ 2 * M ^ 3 := by
  obtain ⟨T, hT⟩ := abc_pow h 1
  refine ⟨T, fun a b c M ha hb hab habc hM ↦ ?_⟩
  have h1 := hT a b c ha hb hab habc
  have hc : 0 < c := by omega
  have h2 : c * c ^ 3 ≤ (T ^ 2 * M ^ 3) * c ^ 3 := by
    calc c * c ^ 3 = (c ^ (1 + 1)) ^ 2 := by ring
      _ ≤ (T * naturalRadical (a * b * c) ^ (1 + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = T ^ 2 * (naturalRadical (a * b * c) ^ 2) ^ 3 := by ring
      _ ≤ T ^ 2 * (M * c) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 3)
      _ = (T ^ 2 * M ^ 3) * c ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

theorem rad_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos)

/-- If every prime factor of `m` is at most `P`, then `rad m ≤ 4 ^ P` (via `rad m ∣ P#`). -/
theorem rad_le_four_pow {m P : ℕ} (h : ∀ p ∈ m.primeFactors, p ≤ P) :
    naturalRadical m ≤ 4 ^ P := by
  refine le_trans (Nat.le_of_dvd (primorial_pos P) ?_) (primorial_le_four_pow P)
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (h p hp), Nat.prime_of_mem_primeFactors hp⟩

theorem rad_factorial_le (n : ℕ) : naturalRadical n.factorial ≤ 4 ^ n :=
  rad_le_four_pow fun _ hp ↦
    ((Nat.prime_of_mem_primeFactors hp).dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp)

theorem rad_two_pow_le (n : ℕ) : naturalRadical (2 ^ n) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [naturalRadical]
  · unfold naturalRadical
    rw [Nat.primeFactors_pow _ hn.ne', Nat.prime_two.primeFactors, Finset.prod_singleton]

/-- `n!` eventually beats `K · A^n`. -/
theorem eventually_lt_factorial (A K : ℕ) : ∀ᶠ n : ℕ in atTop, K * A ^ n < n.factorial := by
  have hε : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  filter_upwards [(FloorSemiring.tendsto_pow_div_factorial_atTop (A : ℝ)).eventually
    (gt_mem_nhds hε)] with n hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_div_iff₀ hf (by positivity)] at hn
  have hA : (0 : ℝ) ≤ (A : ℝ) ^ n := by positivity
  have : ((K * A ^ n : ℕ) : ℝ) < (n.factorial : ℝ) := by push_cast; nlinarith
  exact_mod_cast this

theorem sq_prod_dvd {s : Finset ℕ} {x : ℕ} (hs : ∀ p ∈ s, p.Prime) (h : ∀ p ∈ s, p ^ 2 ∣ x) :
    (∏ p ∈ s, p) ^ 2 ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, mul_pow]
    have hqP : q.Prime := hs q (Finset.mem_insert_self q s)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h q (Finset.mem_insert_self q s))
      (ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ h p (Finset.mem_insert_of_mem hp)))
    refine Nat.Coprime.pow 2 2 (Nat.coprime_prod_right_iff.2 fun p hp ↦ ?_)
    exact (Nat.coprime_primes hqP (hs p (Finset.mem_insert_of_mem hp))).2
      (fun e ↦ hq (e ▸ hp))

/-- A nonzero powerful number `x` satisfies `rad(x)^2 ≤ x`. -/
theorem rad_sq_le_of_powerful {x : ℕ} (hx : x ≠ 0) (h : FC.Nat.Powerful x) :
    naturalRadical x ^ 2 ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx)
    (sq_prod_dvd (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) h)

/-- If `X + 1` is powerful and `rad X ≤ R`, then `X + 1 ≤ T^2 R^6`. -/
theorem bound_add_one {T : ℕ} (hT : ∀ a b c M : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      naturalRadical (a * b * c) ^ 2 ≤ M * c → c ≤ T ^ 2 * M ^ 3)
    {X R : ℕ} (hX : 0 < X) (hR : naturalRadical X ≤ R) (hp : FC.Nat.Powerful (X + 1)) :
    X + 1 ≤ T ^ 2 * (R ^ 2) ^ 3 := by
  refine hT X 1 (X + 1) (R ^ 2) hX one_pos (Nat.coprime_one_right _) rfl ?_
  rw [mul_one]
  calc naturalRadical (X * (X + 1)) ^ 2
      ≤ (naturalRadical X * naturalRadical (X + 1)) ^ 2 :=
        Nat.pow_le_pow_left (rad_mul_le hX.ne' (by omega)) 2
    _ = naturalRadical X ^ 2 * naturalRadical (X + 1) ^ 2 := mul_pow _ _ _
    _ ≤ R ^ 2 * (X + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hR 2) (rad_sq_le_of_powerful (by omega) hp)

/-- If `X - 1` is powerful, `2 ≤ X` and `rad X ≤ R`, then `X ≤ T^2 R^6`. -/
theorem bound_sub_one {T : ℕ} (hT : ∀ a b c M : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      naturalRadical (a * b * c) ^ 2 ≤ M * c → c ≤ T ^ 2 * M ^ 3)
    {X R : ℕ} (hX : 2 ≤ X) (hR : naturalRadical X ≤ R) (hp : FC.Nat.Powerful (X - 1)) :
    X ≤ T ^ 2 * (R ^ 2) ^ 3 := by
  refine hT (X - 1) 1 X (R ^ 2) (by omega) one_pos (Nat.coprime_one_right _) (by omega) ?_
  rw [mul_one]
  calc naturalRadical ((X - 1) * X) ^ 2
      ≤ (naturalRadical (X - 1) * naturalRadical X) ^ 2 :=
        Nat.pow_le_pow_left (rad_mul_le (by omega) (by omega)) 2
    _ = naturalRadical (X - 1) ^ 2 * naturalRadical X ^ 2 := mul_pow _ _ _
    _ ≤ (X - 1) * R ^ 2 :=
        Nat.mul_le_mul (rad_sq_le_of_powerful (by omega) hp) (Nat.pow_le_pow_left hR 2)
    _ ≤ R ^ 2 * X := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le X 1)

theorem four_pow_six (n : ℕ) : ((4 ^ n) ^ 2) ^ 3 = 4096 ^ n := by
  rw [← pow_mul, ← pow_mul, mul_comm, pow_mul]; norm_num

/-- Alpöge's statement implies `Erdos936.erdos_936.variants.two_pow_add_one`. -/
theorem fc_erdos_936_two_pow_add_one_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_variants_two_pow_add_one_statement := by
  obtain ⟨T, hT⟩ := abc_sq h
  show ∀ᶠ n : ℕ in atTop, ¬ FC.Nat.Powerful (2 ^ n + 1)
  filter_upwards [eventually_gt_atTop (T ^ 2 * (2 ^ 2) ^ 3)] with n hn hp
  have := bound_add_one hT (Nat.two_pow_pos n) (rad_two_pow_le n) hp
  have := Nat.lt_two_pow_self (n := n)
  omega

/-- Alpöge's statement implies `Erdos936.erdos_936.variants.two_pow_sub_one`. -/
theorem fc_erdos_936_two_pow_sub_one_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_variants_two_pow_sub_one_statement := by
  obtain ⟨T, hT⟩ := abc_sq h
  show ∀ᶠ n : ℕ in atTop, ¬ FC.Nat.Powerful (2 ^ n - 1)
  filter_upwards [eventually_gt_atTop (T ^ 2 * (2 ^ 2) ^ 3), eventually_ge_atTop 1]
    with n hn hn1 hp
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have := bound_sub_one hT h2 (rad_two_pow_le n) hp
  have := Nat.lt_two_pow_self (n := n)
  omega

/-- Alpöge's statement implies `Erdos936.erdos_936.variants.factorial_add_one`. -/
theorem fc_erdos_936_factorial_add_one_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_variants_factorial_add_one_statement := by
  obtain ⟨T, hT⟩ := abc_sq h
  show ∀ᶠ n : ℕ in atTop, ¬ FC.Nat.Powerful (n.factorial + 1)
  filter_upwards [eventually_lt_factorial 4096 (T ^ 2)] with n hn hp
  have := bound_add_one hT (Nat.factorial_pos n) (rad_factorial_le n) hp
  rw [four_pow_six] at this
  omega

/-- Alpöge's statement implies `Erdos936.erdos_936.variants.factorial_sub_one`. -/
theorem fc_erdos_936_factorial_sub_one_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_variants_factorial_sub_one_statement := by
  obtain ⟨T, hT⟩ := abc_sq h
  show ∀ᶠ n : ℕ in atTop, ¬ FC.Nat.Powerful (n.factorial - 1)
  filter_upwards [eventually_lt_factorial 4096 (T ^ 2), eventually_ge_atTop 2] with n hn hn2 hp
  have h2 : 2 ≤ n.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ n.factorial := Nat.factorial_le hn2
  have := bound_sub_one hT h2 (rad_factorial_le n) hp
  rw [four_pow_six] at this
  omega

end Erdos936Bridge

set_option pp.fullNames true in
#print FC.Erdos936.EventuallyNotPowerful
set_option pp.fullNames true in
#print FC.Nat.Powerful
#print FC.Erdos936.erdos_936_variants_two_pow_add_one_statement
#print FC.Erdos936.erdos_936_variants_two_pow_sub_one_statement
#print FC.Erdos936.erdos_936_variants_factorial_add_one_statement
#print FC.Erdos936.erdos_936_variants_factorial_sub_one_statement
#print axioms Erdos936Bridge.fc_erdos_936_two_pow_add_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_two_pow_sub_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_factorial_add_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_factorial_sub_one_of_alpoge
