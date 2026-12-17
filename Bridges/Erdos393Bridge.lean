import Mathlib

/-!
# Bridge: Alpöge's `AbcInequalityRationals.Statement` settles two Formal Conjectures
statements about Erdős Problem 393

* `FC.Erdos393`: copies of `Erdos393.HasWidth`, `Erdos393.f`, `Erdos393.EscapesToInfinity` and of
  the sorry-free helper lemmas `one_le_f`, `factor_dvd`, `factor_pos`, `hasWidth_exists`,
  `f_le_of_hasWidth`, `f_hasWidth`, `escapes_implies_finite_fibre` from
  FormalConjectures/ErdosProblems/393.lean (formal-conjectures @ dafc97c4; the `@[category …]`
  attributes are dropped), and of the statements of `Erdos393.erdos_393` and
  `Erdos393.erdos_393.variants.infinitely_often_one` (each sorry'd theorem turned into a
  `def … : Prop`).
* `AbcInequalityRationals`: copy of the definitions and `Statement` from
  statements_only/AbcInequalityRationals.lean.

Results: Alpöge's statement implies `erdos_393` (`f n → ∞`), and it implies the NEGATION of
`erdos_393.variants.infinitely_often_one` (so `{n | f n = 1}` is finite: the FC "question"
is answered in the negative).

Only the case `n = 0` (exponent `1 + 1 = 2`) of Alpöge's statement is used, and the constant
`tower 3 90` is never unfolded: it is generalized to an arbitrary natural number.
-/

namespace FC.Erdos393

open Filter
open scoped Nat

/-- Distinct factors of `n!` with exact positive diameter `m`.
Both endpoints are used. Interior integers may be omitted. Positivity of every
factor follows from the nonzero factorial product. -/
def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial

/--
`f n` is $f(n)$, the minimal $m \geq 1$ such that $n! = a_1 \cdots a_t$ with
$a_1 < \cdots < a_t = a_1 + m$. The factors are recorded as a finite set
$s \subseteq [a, a + m]$ of natural numbers that contains $a = a_1$ and $a + m = a_t$. Since
$m \geq 1$ there are at least two factors, and they are positive because $n! \neq 0$.

Such a factorisation exists for $n \geq 2$. For $n \leq 1$ there is none, since $n! = 1$, and
`f n` is the junk value `0`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

/-- For $n \geq 2$ the factorisation $n! = 1 \cdot 2 \cdots n$ exists, so `f n` is a true
minimum and $f(n) \geq 1$. -/
theorem one_le_f (n : ℕ) (hn : 2 ≤ n) : 1 ≤ f n := by
  have hprod : ∏ i ∈ Finset.Ico 1 (n + 1), i = n ! := Finset.prod_Ico_id_eq_factorial n
  refine le_csInf ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩ fun _ hm ↦ hm.1
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/--
Let $f(n)$ denote the minimal $m\geq 1$ such that
$$n! = a_1\cdots a_t$$
with $a_1<\cdots <a_t=a_1+m$. What is the behaviour of $f(n)$?

We formalise the question as: does $f(n) \to \infty$? A result of Luca [Lu02] implies a positive
answer, conditional on the $abc$ conjecture (see `Erdos393.erdos_393.variants.luca`).
-/
def erdos_393_statement : Prop := Tendsto f atTop atTop

/--
Erdős and Graham [ErGr80, p. 76] write that they do not even know whether $f(n) = 1$ for infinitely
many $n$, that is, whether a factorial is the product of two consecutive integers infinitely
often.
-/
def infinitely_often_one_statement : Prop :=
    {n : ℕ | f n = 1}.Infinite

/-- The minimum width tends to infinity. -/
def EscapesToInfinity : Prop := Tendsto f atTop atTop

/-- Every selected factor divides the factorial. -/
theorem factor_dvd {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : x ∣ n.factorial := by
  rw [← hp]
  exact Finset.dvd_prod_of_mem id hx

/-- The factorial product rules out a zero factor. -/
theorem factor_pos {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : 0 < x := by
  have hd := factor_dvd hp hx
  have hn := Nat.factorial_ne_zero n
  by_contra h
  have hx0 : x = 0 := by omega
  subst x
  exact hn (by simpa using hd)

/-- A factorization exists on the intended domain. -/
theorem hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- An admissible diameter bounds the minimum. -/
theorem f_le_of_hasWidth {n m : ℕ} (hm : HasWidth n m) : f n ≤ m :=
  Nat.sInf_le hm

/-- The infimum is attained, so it is a genuine admissible minimum. -/
theorem f_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (f n) := by
  exact Nat.sInf_mem (hasWidth_exists n hn)

/-- Escape to infinity would force every fixed-width fibre to be finite. -/
theorem escapes_implies_finite_fibre (h : EscapesToInfinity) (m : ℕ) :
    Set.Finite {n : ℕ | f n = m} := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp h) (m + 1)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change n < N
  by_contra hge
  have hb := hN n (by omega)
  change f n = m at hn
  omega

end FC.Erdos393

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

namespace Erdos393Bridge

open Filter
open scoped Nat
open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- The case `n = 0` (`ε = 1`) of Alpöge's statement, in natural numbers, with the constant
`tower 3 90` hidden behind an existential. -/
theorem abc_two (h : AbcInequalityRationals.Statement) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ T * naturalRadical (a * b * c) ^ 2 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, NaturalInequalityAt (1 / (((0 : ℕ) : ℝ) + 1)) (K : ℝ) := ⟨_, h 0⟩
  refine ⟨K + 1, by omega, ?_⟩
  intro a b c ha hb hab habc
  have h1 := hK a b c ha hb hab habc
  have he : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast] at h1
  have h2 : (c : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (naturalRadical (a * b * c) : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ 2 := by positivity
    push_cast at h1 ⊢
    nlinarith
  exact_mod_cast h2

/-- The radical of a number all of whose prime factors are `≤ n` is at most `4 ^ n`. -/
theorem naturalRadical_le_four_pow {x n : ℕ} (hx : ∀ p, p.Prime → p ∣ x → p ≤ n) :
    naturalRadical x ≤ 4 ^ n := by
  refine le_trans ?_ (primorial_le_four_pow n)
  unfold naturalRadical primorial
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hx p hpp (Nat.dvd_of_mem_primeFactors hp)), hpp⟩
  · intro p hp _
    simp only [Finset.mem_filter] at hp
    exact hp.2.one_lt.le

/-- Core estimate: a factorisation of `n!` of width `m ≤ n` forces `n! ≤ (m * T * 16 ^ n) ^ (m + 1)`. -/
theorem factorial_le_of_hasWidth {T n m : ℕ} (hT : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
      a + b = c → c ≤ T * naturalRadical (a * b * c) ^ 2)
    (hmn : m ≤ n) (hw : FC.Erdos393.HasWidth n m) :
    n ! ≤ (m * (T * 16 ^ n)) ^ (m + 1) := by
  obtain ⟨hm, a, s, hs, ha, hb, hp⟩ := hw
  have ha0 : 0 < a := FC.Erdos393.factor_pos hp ha
  have hda : a ∣ n ! := FC.Erdos393.factor_dvd hp ha
  have hdb : a + m ∣ n ! := FC.Erdos393.factor_dvd hp hb
  -- `n! ≤ (a + m) ^ (m + 1)`
  have hcard : s.card ≤ m + 1 := by
    have := Finset.card_le_card hs
    simp only [Nat.card_Icc] at this
    omega
  have hprod : n ! ≤ (a + m) ^ (m + 1) := by
    rw [← hp]
    calc s.prod id ≤ (a + m) ^ s.card :=
          Finset.prod_le_pow_card s id (a + m) fun x hx ↦ (Finset.mem_Icc.1 (hs hx)).2
      _ ≤ (a + m) ^ (m + 1) := Nat.pow_le_pow_right (by omega) hcard
  -- reduce to a coprime triple
  set g := Nat.gcd a m with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left m ha0
  have hgm : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right a m)
  set A := a / g
  set B := m / g
  have hA : a = g * A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)).symm
  have hB : m = g * B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)).symm
  have hA0 : 0 < A := Nat.div_pos (Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a m)) hg0
  have hB0 : 0 < B := Nat.div_pos hgm hg0
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg0
  have hC : a + m = g * (A + B) := by rw [Nat.mul_add, ← hA, ← hB]
  have habc := hT A B (A + B) hA0 hB0 hcop rfl
  have hrad : naturalRadical (A * B * (A + B)) ≤ 4 ^ n := by
    apply naturalRadical_le_four_pow
    intro p pp hpd
    rcases (Nat.Prime.dvd_mul pp).1 hpd with h1 | h1
    · rcases (Nat.Prime.dvd_mul pp).1 h1 with h2 | h2
      · exact (Nat.Prime.dvd_factorial pp).1
          (dvd_trans h2 (dvd_trans (Dvd.intro_left g hA.symm) hda))
      · have hpm : p ∣ m := dvd_trans h2 (Dvd.intro_left g hB.symm)
        exact le_trans (Nat.le_of_dvd (by omega) hpm) hmn
    · exact (Nat.Prime.dvd_factorial pp).1
        (dvd_trans h1 (dvd_trans (Dvd.intro_left g hC.symm) hdb))
  have hCle : A + B ≤ T * 16 ^ n := by
    calc A + B ≤ T * naturalRadical (A * B * (A + B)) ^ 2 := habc
      _ ≤ T * (4 ^ n) ^ 2 := Nat.mul_le_mul_left T (Nat.pow_le_pow_left hrad 2)
      _ = T * 16 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have ham : a + m ≤ m * (T * 16 ^ n) := by
    rw [hC]; exact Nat.mul_le_mul hgm hCle
  exact le_trans hprod (Nat.pow_le_pow_left ham _)

/-- Alpöge's statement implies `Erdos393.erdos_393`: `f n → ∞`. -/
theorem fc_erdos_393_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos393.erdos_393_statement := by
  obtain ⟨T, hT1, hT⟩ := abc_two h
  unfold FC.Erdos393.erdos_393_statement
  rw [tendsto_atTop_atTop]
  intro M
  -- `R ^ n < n!` eventually, with `R = (M * T * 16) ^ M`
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Nat.eventually_pow_lt_factorial_sub ((M * T * 16) ^ M) 0)
  refine ⟨N + M + 2, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hn2 : 2 ≤ n := by omega
  have h1 := FC.Erdos393.one_le_f n hn2
  have hw := FC.Erdos393.f_hasWidth n hn2
  set m := FC.Erdos393.f n
  have hfac := factorial_le_of_hasWidth hT (by omega) hw
  have hR := hN n (by omega)
  rw [Nat.sub_zero] at hR
  have hMT : 1 ≤ M * T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hbase : m * (T * 16 ^ n) ≤ (M * T * 16) ^ n := by
    calc m * (T * 16 ^ n) ≤ M * (T * 16 ^ n) := Nat.mul_le_mul_right _ hlt.le
      _ = (M * T) * 16 ^ n := by ring
      _ ≤ (M * T) ^ n * 16 ^ n := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = (M * T * 16) ^ n := (mul_pow _ _ _).symm
  have hbig : (m * (T * 16 ^ n)) ^ (m + 1) ≤ ((M * T * 16) ^ M) ^ n := by
    calc (m * (T * 16 ^ n)) ^ (m + 1) ≤ ((M * T * 16) ^ n) ^ (m + 1) :=
          Nat.pow_le_pow_left hbase _
      _ ≤ ((M * T * 16) ^ n) ^ M :=
          Nat.pow_le_pow_right (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))) (by omega)
      _ = ((M * T * 16) ^ M) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n M]
  omega

/-- Alpöge's statement implies the NEGATION of `Erdos393.erdos_393.variants.infinitely_often_one`:
`f n = 1` holds for only finitely many `n`. -/
theorem fc_not_infinitely_often_one_of_alpoge (h : AbcInequalityRationals.Statement) :
    ¬ FC.Erdos393.infinitely_often_one_statement := fun hi ↦
  hi (FC.Erdos393.escapes_implies_finite_fibre (fc_erdos_393_of_alpoge h) 1)

end Erdos393Bridge

#print FC.Erdos393.erdos_393_statement
#print FC.Erdos393.infinitely_often_one_statement
#print axioms Erdos393Bridge.fc_erdos_393_of_alpoge
#print axioms Erdos393Bridge.fc_not_infinitely_often_one_of_alpoge
