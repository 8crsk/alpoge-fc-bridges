import Mathlib

/-!
# Bridge: Alpöge's `AbcInequalityRationals.Statement` implies `Erdos977.erdos_977.variants.factorial`

* `FC.Nat`: copy of `Nat.maxPrimeFac` from FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean
  (formal-conjectures @ dafc97c4). It lives in `FC.Nat` because Mathlib d13f23b7 has its own
  `Nat.maxPrimeFac` (`n.primeFactorsList.getLastD n`; the two agree, but this bridge uses the FC
  copy throughout).
* `FC.Erdos977`: copy of the statement of `Erdos977.erdos_977.variants.factorial` from
  FormalConjectures/ErdosProblems/977.lean (the sorry'd theorem turned into a `def … : Prop`).
  The only textual change is `Nat.maxPrimeFac` ↦ `FC.Nat.maxPrimeFac`, so that the FC copy is used
  (the `#print` at the end of the file shows the elaborated constant).
* `AbcInequalityRationals`: copy of the definitions and `Statement` from
  statements_only/AbcInequalityRationals.lean.

Proof idea. Let `P = P(n! + 1)`. The abc triple `n! + 1 = (n! + 1)` with `ε = 1` (the case `n = 0`
of Alpöge's statement) gives `n! + 1 ≤ T · rad(n! (n! + 1))^2`. Every prime factor of `n!` is
`≤ n` and every prime factor of `n! + 1` is `≤ P`, so `rad(n! (n!+1)) ≤ 4^n · 4^P`. If `P ≤ C n`
this gives `n! < T · (16 · 16^C)^n`, false for large `n`. Hence `P(n!+1) > C n` eventually, for
every `C`. The tower constant is never unfolded.
-/

namespace FC.Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

example : maxPrimeFac 0 = 0 := by decide +kernel
example : maxPrimeFac 1 = 1 := rfl
example : maxPrimeFac 12 = 3 := by decide +kernel
example : maxPrimeFac 97 = 97 := by decide +kernel
example : maxPrimeFac 125 = 5 := by decide +kernel
example : maxPrimeFac 360 = 5 := by decide +kernel

end FC.Nat

namespace FC.Erdos977

open Filter

/--
In [Er65b] Erdős also asks about $P(n!+1)$: is it true that $P(n!+1)/n\to\infty$? This appears to
be open still. Murty and Wong [MuWo02] proved that $P(n!+1)>(1+o(1))n\log n$ assuming the abc
conjecture.
-/
def erdos_977_variants_factorial_statement : Prop :=
    Tendsto (fun n : ℕ ↦ (FC.Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop

end FC.Erdos977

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

namespace Erdos977Bridge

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

/-- Every prime factor of a nonzero `n` is at most the FC `maxPrimeFac n` (the proof of FC's
`Nat.le_maxPrimeFac`, run against the FC copy). -/
theorem le_fc_maxPrimeFac {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ FC.Nat.maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((Nat.primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (Nat.primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [FC.Nat.maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

/-- For every `C`, eventually `C n < P(n! + 1)`. -/
theorem eventually_lt_maxPrimeFac (h : AbcInequalityRationals.Statement) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * n < FC.Nat.maxPrimeFac (n.factorial + 1) := by
  obtain ⟨T, hT⟩ := abc_pow h 0
  filter_upwards [eventually_lt_factorial ((4 * 4 ^ C) ^ 2) T] with n hn
  by_contra hle
  push Not at hle
  have hc := hT n.factorial 1 (n.factorial + 1) (Nat.factorial_pos n) one_pos
    (Nat.coprime_one_right _) rfl
  have hrad : naturalRadical (n.factorial * 1 * (n.factorial + 1)) ≤ (4 * 4 ^ C) ^ n := by
    rw [mul_one]
    calc naturalRadical (n.factorial * (n.factorial + 1))
        ≤ naturalRadical n.factorial * naturalRadical (n.factorial + 1) :=
          rad_mul_le (Nat.factorial_ne_zero n) (by omega)
      _ ≤ 4 ^ n * 4 ^ FC.Nat.maxPrimeFac (n.factorial + 1) :=
          Nat.mul_le_mul (rad_factorial_le n) (rad_le_four_pow fun p hp ↦
            le_fc_maxPrimeFac (by omega) (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp))
      _ ≤ 4 ^ n * 4 ^ (C * n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle)
      _ = (4 * 4 ^ C) ^ n := by rw [mul_pow, pow_mul]
  have hb : n.factorial + 1 ≤ T * ((4 * 4 ^ C) ^ 2) ^ n := by
    calc n.factorial + 1 = (n.factorial + 1) ^ (0 + 1) := by ring
      _ ≤ T * naturalRadical (n.factorial * 1 * (n.factorial + 1)) ^ (0 + 2) := hc
      _ ≤ T * ((4 * 4 ^ C) ^ n) ^ (0 + 2) := by gcongr
      _ = T * ((4 * 4 ^ C) ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, show n * (0 + 2) = 2 * n by ring]
  omega

/-- Alpöge's statement implies `Erdos977.erdos_977.variants.factorial`. -/
theorem fc_erdos_977_variants_factorial_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos977.erdos_977_variants_factorial_statement := by
  rw [FC.Erdos977.erdos_977_variants_factorial_statement, tendsto_atTop]
  intro b
  obtain ⟨C, hC⟩ := exists_nat_ge b
  filter_upwards [eventually_lt_maxPrimeFac h C, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ hnpos]
  calc b * n ≤ C * n := mul_le_mul_of_nonneg_right hC hnpos.le
    _ ≤ FC.Nat.maxPrimeFac (n.factorial + 1) := by exact_mod_cast hn.le

end Erdos977Bridge

set_option pp.fullNames true in
#print FC.Erdos977.erdos_977_variants_factorial_statement
#print axioms Erdos977Bridge.fc_erdos_977_variants_factorial_of_alpoge
