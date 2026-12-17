import Mathlib

/-!
# Bridge: Alpöge's `AbcInequalityRationals.Statement` implies `FermatCatalanConjecture.fermat_catalan`

* `FC.FermatCatalanConjecture`: copies of `FermatCatalanSet'`, `FermatCatalanSet`,
  `fermatCatalanConjecture` and of the statement of `fermat_catalan` from
  FormalConjectures/Wikipedia/FermatCatalanConjecture.lean (formal-conjectures @ dafc97c4; the
  sorry'd theorem turned into a `def … : Prop`). As in FC, `open scoped Function` (for `on`) is
  issued at the top level.
* `AbcInequalityRationals`: copy of the definitions and `Statement` from
  statements_only/AbcInequalityRationals.lean.

Proof idea. For positive integers with `1/m + 1/n + 1/k < 1` one has
`1/m + 1/n + 1/k ≤ 41/42` (cleared of denominators: `42 (nk + mk + mn) ≤ 41 mnk`). Put
`x = a^m`, `y = b^n`, `z = c^k`, `D = mnk`, `S = nk + mk + mn`. Then `rad(xyz) ≤ abc` and
`(abc)^D ≤ z^S`. The case `n = 41` (`ε = 1/42`) of Alpöge's statement, raised to the 42nd power,
gives `z^42 ≤ T · rad(xyz)^43`. Hence
`z^(1764 D) ≤ T^(42 D) · (abc)^(1806 D) ≤ T^(42 D) · z^(1806 S) ≤ T^(42 D) · z^(1763 D)`,
so `z ≤ T^42`, and also `x, y < z`. Every triple `(x, y, z)` in `FermatCatalanSet` therefore lies in
the finite box `[0, T^42]^3`. Only `gcd(a, b) = 1` is used. The tower constant is never unfolded.
-/

open scoped Function

namespace FC.FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

/--
The **Fermat–Catalan conjecture** states that the equation
$a^m + b^n = c^k$ has only finitely many solutions $(a,b,c,m,n,k)$ with distinct triplets of values
$(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def fermat_catalan_statement : Prop := fermatCatalanConjecture

end FC.FermatCatalanConjecture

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

namespace FermatCatalanBridge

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

theorem rad_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos)

theorem rad_pow {x e : ℕ} (he : e ≠ 0) : naturalRadical (x ^ e) = naturalRadical x := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow _ he]

/-- `1/m + 1/n + 1/k < 1` implies `≤ 41/42`, cleared of denominators, for `m ≤ n ≤ k`. -/
theorem ineq_sorted {m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hnk : n ≤ k)
    (h : n * k + m * k + m * n < m * n * k) :
    42 * (n * k + m * k + m * n) ≤ 41 * (m * n * k) := by
  rcases Nat.lt_or_ge m 4 with hm4 | hm4
  · interval_cases m
    · nlinarith
    · rcases Nat.lt_or_ge n 6 with hn6 | hn6
      · interval_cases n <;> omega
      · nlinarith [Nat.mul_le_mul_right k hn6]
    · rcases Nat.lt_or_ge n 4 with hn4 | hn4
      · interval_cases n; omega
      · nlinarith [Nat.mul_le_mul_right k hn4]
  · nlinarith [Nat.mul_le_mul_right (n * k) hm4, Nat.mul_le_mul_right (m * k) (hm4.trans hmn),
      Nat.mul_le_mul_right (m * n) ((hm4.trans hmn).trans hnk)]

/-- `1/m + 1/n + 1/k < 1` implies `≤ 41/42`, cleared of denominators. -/
theorem ineq_41_42 {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : n * k + m * k + m * n < m * n * k) :
    42 * (n * k + m * k + m * n) ≤ 41 * (m * n * k) := by
  rcases le_total m n with h1 | h1 <;> rcases le_total n k with h2 | h2 <;>
    rcases le_total m k with h3 | h3
  · exact ineq_sorted hm h1 h2 h
  · exact ineq_sorted hm h1 h2 h
  · have := ineq_sorted hm h3 h2 (by linarith); linarith
  · have := ineq_sorted hk h3 h1 (by linarith); linarith
  · have := ineq_sorted hn h1 h3 (by linarith); linarith
  · have := ineq_sorted hn h2 h3 (by linarith); linarith
  · have := ineq_sorted hk h2 h1 (by linarith); linarith
  · have := ineq_sorted hk h2 h1 (by linarith); linarith

/-- The core bound: every Fermat–Catalan solution has `c^k ≤ B` for one `B`. -/
theorem core_bound (h : AbcInequalityRationals.Statement) :
    ∃ B : ℕ, ∀ a b c m n k : ℕ, 0 < a → 0 < b → 0 < m → 0 < n → 0 < k → a.Coprime b →
      n * k + m * k + m * n < m * n * k → a ^ m + b ^ n = c ^ k → c ^ k ≤ B := by
  obtain ⟨T, hT⟩ := abc_pow h 41
  refine ⟨T ^ 42, ?_⟩
  intro a b c m n k ha hb hm hn hk hab hS heq
  have hx : 0 < a ^ m := pow_pos ha m
  have hy : 0 < b ^ n := pow_pos hb n
  have hz : 0 < c ^ k := by omega
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, zero_pow hk.ne'] at hz; omega
    · exact h0
  have h1 : (c ^ k) ^ 42 ≤ T * naturalRadical (a ^ m * b ^ n * c ^ k) ^ 43 :=
    hT _ _ _ hx hy (Nat.Coprime.pow m n hab) heq
  have hR : naturalRadical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    calc naturalRadical (a ^ m * b ^ n * c ^ k)
        ≤ naturalRadical (a ^ m * b ^ n) * naturalRadical (c ^ k) :=
          rad_mul_le (by positivity) hz.ne'
      _ ≤ naturalRadical (a ^ m) * naturalRadical (b ^ n) * naturalRadical (c ^ k) :=
          Nat.mul_le_mul_right _ (rad_mul_le hx.ne' hy.ne')
      _ = naturalRadical a * naturalRadical b * naturalRadical c := by
          rw [rad_pow hm.ne', rad_pow hn.ne', rad_pow hk.ne']
      _ ≤ a * b * c := by
          gcongr
          · exact rad_le_self ha.ne'
          · exact rad_le_self hb.ne'
          · exact rad_le_self hc.ne'
  have hP : (a * b * c) ^ (m * n * k) ≤ (c ^ k) ^ (n * k + m * k + m * n) := by
    calc (a * b * c) ^ (m * n * k)
        = (a ^ m) ^ (n * k) * (b ^ n) ^ (m * k) * (c ^ k) ^ (m * n) := by ring
      _ ≤ (c ^ k) ^ (n * k) * (c ^ k) ^ (m * k) * (c ^ k) ^ (m * n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_left (by omega) _))
      _ = (c ^ k) ^ (n * k + m * k + m * n) := by rw [← pow_add, ← pow_add]
  have h41 := ineq_41_42 hm hn hk hS
  have hD : 0 < m * n * k := by positivity
  set z := c ^ k with hzdef
  set D := m * n * k with hDdef
  set S := n * k + m * k + m * n with hSdef
  have key : z ^ (1763 * D) * z ^ D ≤ z ^ (1763 * D) * (T ^ 42) ^ D := by
    calc z ^ (1763 * D) * z ^ D = (z ^ 42) ^ (42 * D) := by ring
      _ ≤ (T * naturalRadical (a ^ m * b ^ n * z) ^ 43) ^ (42 * D) := Nat.pow_le_pow_left h1 _
      _ ≤ (T * (a * b * c) ^ 43) ^ (42 * D) := by gcongr
      _ = (T ^ 42) ^ D * ((a * b * c) ^ D) ^ (43 * 42) := by ring
      _ ≤ (T ^ 42) ^ D * (z ^ S) ^ (43 * 42) := by gcongr
      _ = (T ^ 42) ^ D * z ^ (43 * (42 * S)) := by ring
      _ ≤ (T ^ 42) ^ D * z ^ (43 * (41 * D)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by omega))
      _ = z ^ (1763 * D) * (T ^ 42) ^ D := by ring
  have := Nat.le_of_mul_le_mul_left key (by positivity)
  exact (Nat.pow_le_pow_iff_left hD.ne').1 this

/-- Alpöge's statement implies `FermatCatalanConjecture.fermat_catalan`. -/
theorem fc_fermat_catalan_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.FermatCatalanConjecture.fermat_catalan_statement := by
  obtain ⟨B, hB⟩ := core_bound h
  unfold FC.FermatCatalanConjecture.fermat_catalan_statement
    FC.FermatCatalanConjecture.fermatCatalanConjecture FC.FermatCatalanConjecture.FermatCatalanSet
  apply ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))).subset
  rintro _ ⟨f, ⟨hpos, hcop, heq, hsum⟩, rfl⟩
  have hab : Nat.Coprime (f 0) (f 1) :=
    hcop (show (0 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) by simp)
      (show (1 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) by simp) (by decide)
  have hI : Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  have hm : (0 : ℝ) < f 3 := by exact_mod_cast hpos 3
  have hn : (0 : ℝ) < f 4 := by exact_mod_cast hpos 4
  have hk : (0 : ℝ) < f 5 := by exact_mod_cast hpos 5
  have hS : f 4 * f 5 + f 3 * f 5 + f 3 * f 4 < f 3 * f 4 * f 5 := by
    replace hsum : 1 / (f 3 : ℝ) + 1 / (f 4 : ℝ) + 1 / (f 5 : ℝ) < 1 := by linarith
    rw [div_add_div _ _ hm.ne' hn.ne', div_add_div _ _ (by positivity) hk.ne',
      div_lt_one (by positivity)] at hsum
    have : ((f 4 * f 5 + f 3 * f 5 + f 3 * f 4 : ℕ) : ℝ) < ((f 3 * f 4 * f 5 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hz := hB (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (hpos 0) (hpos 1) (hpos 3) (hpos 4)
    (hpos 5) hab hS heq
  have hx : 0 < f 0 ^ f 3 := pow_pos (hpos 0) _
  have hy : 0 < f 1 ^ f 4 := pow_pos (hpos 1) _
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end FermatCatalanBridge

#print FC.FermatCatalanConjecture.fermat_catalan_statement
#print axioms FermatCatalanBridge.fc_fermat_catalan_of_alpoge
