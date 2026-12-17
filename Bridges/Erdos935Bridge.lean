import Mathlib

/-!
# Bridge: Alpöge's `AbcInequalityRationals.Statement` implies `Erdos935.erdos_935.parts.iii`

* `FC.Erdos367`: copy of `Erdos367.B` from FormalConjectures/ErdosProblems/367.lean
  (formal-conjectures @ dafc97c4).
* `FC.Erdos935`: copy of the statement of `Erdos935.erdos_935.parts.iii` from
  FormalConjectures/ErdosProblems/935.lean (the sorry'd theorem turned into a `def … : Prop`).
* `AbcInequalityRationals`: copy of the definitions and `Statement` from
  statements_only/AbcInequalityRationals.lean.

Proof idea. Put `P = n (n+1) ⋯ (n+ℓ)`, `X = n (n+1) (n+2)` and `Q = Q₂(P) = B 2 P`. Comparing
exponents prime by prime gives `rad(X)^2 · Q ≤ (4^ℓ)^2 · X · P`: a prime `p > ℓ` divides at most
one of `n, …, n+ℓ`, so if `p ∣ X` then `v_p(P) = v_p(X)`. The abc triple
`n(n+2) + 1 = (n+1)^2` with `ε = 1/4` (the case `n = 3` of Alpöge's statement) gives
`(n+1)^8 ≤ T · rad(X)^5`. Together, `Q^5 · n ≤ D · (n^(ℓ+1))^5` for large `n`, so
`Q / n^(ℓ+1) → 0`. The constant `tower 3 126` is never unfolded.
-/

namespace FC.Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end FC.Erdos367

namespace FC.Erdos935

open Filter

/--
For any integer $n=\prod p^{k_p}$ let $Q_2(n)$ be the powerful part of $n$, so that
$$Q_2(n) = \prod_{\substack{p\\ k_p\geq 2}}p^{k_p}.$$
If $\ell\geq 2$ then is
$$\lim_{n\to \infty}\frac{Q_2(n(n+1)\cdots(n+\ell))}{n^{\ell+1}}=0?$$

This is the third part. The restriction $\ell \geq 2$ is needed: for $\ell = 1$ the Pell solutions of
`erdos_935.variants.mahler` give $Q_2(n(n+1)) = n(n+1)$ infinitely often.
-/
def parts_iii_statement : Prop :=
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)

end FC.Erdos935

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

namespace Erdos935Bridge

open Filter
open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- The case `n = 3` (`ε = 1/4`) of Alpöge's statement, raised to the 4th power, in natural
numbers, with the constant `tower 3 126` hidden behind an existential. -/
theorem abc_quarter (h : AbcInequalityRationals.Statement) :
    ∃ T : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ^ 4 ≤ T * naturalRadical (a * b * c) ^ 5 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, NaturalInequalityAt (1 / (((3 : ℕ) : ℝ) + 1)) (K : ℝ) := ⟨_, h 3⟩
  refine ⟨K ^ 4, ?_⟩
  intro a b c ha hb hab habc
  have h1 := hK a b c ha hb hab habc
  have he : (1 : ℝ) + 1 / (((3 : ℕ) : ℝ) + 1) = 5 / 4 := by norm_num
  rw [he] at h1
  set r : ℝ := (naturalRadical (a * b * c) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have h4 : (r ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) = r ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]; norm_num
  have h2 : (c : ℝ) ^ 4 ≤ ((K : ℝ) * r ^ ((5 : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
  rw [mul_pow, h4] at h2
  have h3 : ((c ^ 4 : ℕ) : ℝ) ≤ ((K ^ 4 * naturalRadical (a * b * c) ^ 5 : ℕ) : ℝ) := by
    push_cast; rw [← hr]; exact h2
  exact_mod_cast h3

/-- Splitting `n (n+1) ⋯ (n+ℓ)` as `(n (n+1) (n+2)) · ((n+3) ⋯ (n+ℓ))`. -/
theorem prod_split {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∏ m ∈ Finset.Icc n (n + ℓ), m =
      (∏ m ∈ Finset.Ico n (n + 3), m) * ∏ m ∈ Finset.Ico (n + 3) (n + ℓ + 1), m := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_consecutive _ (by omega) (by omega)]

theorem prod_three (n : ℕ) : ∏ m ∈ Finset.Ico n (n + 3), m = n * ((n + 1) * (n + 2)) := by
  rw [show Finset.Ico n (n + 3) = {n, n + 1, n + 2} by ext; simp; omega]
  simp

/-- A prime `p > ℓ` dividing `n (n+1) (n+2)` has the same exponent there as in
`n (n+1) ⋯ (n+ℓ)`. -/
theorem factorization_eq {n ℓ p : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) (pp : p.Prime) (hpl : ℓ < p)
    (hpX : p ∣ ∏ m ∈ Finset.Ico n (n + 3), m) :
    (∏ m ∈ Finset.Icc n (n + ℓ), m).factorization p =
      (∏ m ∈ Finset.Ico n (n + 3), m).factorization p := by
  have hY : ¬ p ∣ ∏ m ∈ Finset.Ico (n + 3) (n + ℓ + 1), m := by
    intro hY
    obtain ⟨m', hm', hpm'⟩ := (Prime.dvd_finsetProd_iff pp.prime _).1 hY
    obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff pp.prime _).1 hpX
    simp only [Finset.mem_Ico] at hm hm'
    have hd : p ∣ m' - m := Nat.dvd_sub hpm' hpm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hX0 : ∏ m ∈ Finset.Ico n (n + 3), m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega
  have hY0 : ∏ m ∈ Finset.Ico (n + 3) (n + ℓ + 1), m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega
  rw [prod_split hℓ, Nat.factorization_mul hX0 hY0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hY, add_zero]

/-- `N = ∏_{p ∈ F} p ^ v_p(N)` for any `F ⊇ primeFactors N`. -/
theorem prod_pow_factorization_of_subset {N : ℕ} {F : Finset ℕ} (hN : N ≠ 0)
    (hF : N.primeFactors ⊆ F) : ∏ p ∈ F, p ^ N.factorization p = N := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  rw [Finsupp.prod_of_support_subset _ (by simpa using hF) (· ^ ·) (fun _ _ ↦ pow_zero _)]

/-- `rad N = ∏_{p ∈ F} p ^ [p ∣ N]` for any `F ⊇ primeFactors N`. -/
theorem naturalRadical_eq_prod {N : ℕ} {F : Finset ℕ} (hF : N.primeFactors ⊆ F) :
    naturalRadical N = ∏ p ∈ F, p ^ (if p ∈ N.primeFactors then 1 else 0) := by
  unfold naturalRadical
  rw [← Finset.prod_subset hF (fun p _ hp ↦ by simp [hp])]
  exact Finset.prod_congr rfl fun p hp ↦ by simp [hp]

/-- `B 2 N = ∏_{p ∣ N} p ^ (if 2 ≤ v_p(N) then v_p(N) else 0)`. -/
theorem B_eq_prod (N : ℕ) : FC.Erdos367.B 2 N =
    ∏ p ∈ N.primeFactors, p ^ (if 2 ≤ N.factorization p then N.factorization p else 0) := by
  unfold FC.Erdos367.B
  rw [Finset.prod_filter, Nat.support_factorization]
  exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp

/-- The product of the primes `≤ ℓ` in a set of primes is at most `4 ^ ℓ`. -/
theorem prod_small_le {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (ℓ : ℕ) :
    ∏ p ∈ F, p ^ (if p ≤ ℓ then 1 else 0) ≤ 4 ^ ℓ := by
  calc ∏ p ∈ F, p ^ (if p ≤ ℓ then 1 else 0) = ∏ p ∈ F with p ≤ ℓ, p := by
        rw [Finset.prod_filter]
        exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp
    _ ≤ primorial ℓ := by
        unfold primorial
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hF p hp.1⟩
        · intro p hp _
          simp only [Finset.mem_filter] at hp
          exact hp.2.one_lt.le
    _ ≤ 4 ^ ℓ := primorial_le_four_pow ℓ

/-- Main local estimate: `rad(X)^2 · Q₂(P) ≤ (4^ℓ)^2 · X · P`. -/
theorem rad_sq_mul_B_le {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    naturalRadical (∏ m ∈ Finset.Ico n (n + 3), m) ^ 2 *
        FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
      (4 ^ ℓ) ^ 2 * (∏ m ∈ Finset.Ico n (n + 3), m) * ∏ m ∈ Finset.Icc n (n + ℓ), m := by
  set X := ∏ m ∈ Finset.Ico n (n + 3), m with hXdef
  set P := ∏ m ∈ Finset.Icc n (n + ℓ), m with hPdef
  have hX0 : X ≠ 0 := Finset.prod_ne_zero_iff.2 fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega
  have hXP : X ∣ P := by rw [hPdef, prod_split hℓ]; exact Dvd.intro _ rfl
  set F := P.primeFactors
  have hXF : X.primeFactors ⊆ F := Nat.primeFactors_mono hXP hP0
  have hFp : ∀ p ∈ F, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  -- write everything as a product over `F`
  rw [naturalRadical_eq_prod hXF, B_eq_prod]
  conv_rhs => rw [← prod_pow_factorization_of_subset hX0 hXF,
    ← prod_pow_factorization_of_subset hP0 (subset_refl F)]
  calc (∏ p ∈ F, p ^ (if p ∈ X.primeFactors then 1 else 0)) ^ 2 *
        ∏ p ∈ F, p ^ (if 2 ≤ P.factorization p then P.factorization p else 0)
      = ∏ p ∈ F, p ^ (2 * (if p ∈ X.primeFactors then 1 else 0) +
          (if 2 ≤ P.factorization p then P.factorization p else 0)) := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, ← pow_add, mul_comm]
    _ ≤ ∏ p ∈ F, p ^ (2 * (if p ≤ ℓ then 1 else 0) + X.factorization p + P.factorization p) := by
        apply Finset.prod_le_prod
        intro p hp
        have pp := hFp p hp
        apply Nat.pow_le_pow_right pp.pos
        by_cases hpX : p ∈ X.primeFactors
        · have hx : 1 ≤ X.factorization p :=
            (Nat.Prime.dvd_iff_one_le_factorization pp hX0).1 (Nat.dvd_of_mem_primeFactors hpX)
          by_cases hpl : p ≤ ℓ
          · simp only [hpX, hpl, ite_true]
            split_ifs <;> omega
          · have he := factorization_eq hn hℓ pp (by omega) (Nat.dvd_of_mem_primeFactors hpX)
            rw [← hPdef, ← hXdef] at he
            simp only [hpX, hpl, ite_true, ite_false]
            split_ifs <;> omega
        · simp only [hpX, ite_false]
          split_ifs <;> omega
    _ = (∏ p ∈ F, p ^ (if p ≤ ℓ then 1 else 0)) ^ 2 * (∏ p ∈ F, p ^ X.factorization p) *
          ∏ p ∈ F, p ^ P.factorization p := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, ← pow_add, ← pow_add, mul_comm]
    _ ≤ (4 ^ ℓ) ^ 2 * (∏ p ∈ F, p ^ X.factorization p) * ∏ p ∈ F, p ^ P.factorization p := by
        gcongr
        exact prod_small_le hFp ℓ

/-- The radical of `n(n+2) · 1 · (n+1)^2` is the radical of `n(n+1)(n+2)`. -/
theorem naturalRadical_triple {n : ℕ} (hn : 1 ≤ n) :
    naturalRadical (n * (n + 2) * 1 * (n + 1) ^ 2) =
      naturalRadical (∏ m ∈ Finset.Ico n (n + 3), m) := by
  unfold naturalRadical
  rw [prod_three]
  congr 1
  rw [mul_one, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_pow _ (by norm_num)]
  ac_rfl

/-- The combined natural-number estimate `Q^5 · n ≤ D · (n^(ℓ+1))^5` for `n ≥ ℓ`. -/
theorem key_bound {T ℓ : ℕ} (hT : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ^ 4 ≤ T * naturalRadical (a * b * c) ^ 5) (hℓ : 2 ≤ ℓ) {n : ℕ} (hn : ℓ ≤ n) :
    FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ^ 5 * n ≤
      (T ^ 2 * ((4 ^ ℓ) ^ 2 * 2 ^ 3 * 2 ^ (ℓ + 1)) ^ 5) * (n ^ (ℓ + 1)) ^ 5 := by
  have hn1 : 1 ≤ n := by omega
  set X := ∏ m ∈ Finset.Ico n (n + 3), m with hXdef
  set P := ∏ m ∈ Finset.Icc n (n + ℓ), m with hPdef
  set Q := FC.Erdos367.B 2 P
  set R := naturalRadical X
  have h1 : R ^ 2 * Q ≤ (4 ^ ℓ) ^ 2 * X * P := rad_sq_mul_B_le hn1 hℓ
  have h2 : (n + 1) ^ 8 ≤ T * R ^ 5 := by
    have := hT (n * (n + 2)) 1 ((n + 1) ^ 2) (by positivity) one_pos (Nat.coprime_one_right _)
      (by ring)
    rw [naturalRadical_triple hn1, ← pow_mul] at this
    exact this
  have hXle : X ≤ (2 * n) ^ 3 := by
    calc X ≤ (n + 2) ^ (Finset.Ico n (n + 3)).card :=
          Finset.prod_le_pow_card _ _ _ fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega
      _ ≤ (2 * n) ^ 3 := by
          rw [Nat.card_Ico, show n + 3 - n = 3 by omega]; exact Nat.pow_le_pow_left (by omega) _
  have hPle : P ≤ (2 * n) ^ (ℓ + 1) := by
    calc P ≤ (n + ℓ) ^ (Finset.Icc n (n + ℓ)).card :=
          Finset.prod_le_pow_card _ _ _ fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega
      _ ≤ (2 * n) ^ (ℓ + 1) := by
          rw [Nat.card_Icc]; exact le_of_eq_of_le (by congr 1; omega)
            (Nat.pow_le_pow_left (by omega) _)
  have h3 : Q ^ 5 * (n + 1) ^ 16 ≤ T ^ 2 * ((4 ^ ℓ) ^ 2 * X * P) ^ 5 := by
    calc Q ^ 5 * (n + 1) ^ 16 = Q ^ 5 * ((n + 1) ^ 8) ^ 2 := by ring
      _ ≤ Q ^ 5 * (T * R ^ 5) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = T ^ 2 * (R ^ 2 * Q) ^ 5 := by ring
      _ ≤ T ^ 2 * ((4 ^ ℓ) ^ 2 * X * P) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 5)
  have h4 : Q ^ 5 * n ^ 16 ≤ (T ^ 2 * ((4 ^ ℓ) ^ 2 * 2 ^ 3 * 2 ^ (ℓ + 1)) ^ 5) *
      (n ^ (ℓ + 1)) ^ 5 * n ^ 15 := by
    calc Q ^ 5 * n ^ 16 ≤ Q ^ 5 * (n + 1) ^ 16 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ T ^ 2 * ((4 ^ ℓ) ^ 2 * X * P) ^ 5 := h3
      _ ≤ T ^ 2 * ((4 ^ ℓ) ^ 2 * (2 * n) ^ 3 * (2 * n) ^ (ℓ + 1)) ^ 5 := by gcongr
      _ = (T ^ 2 * ((4 ^ ℓ) ^ 2 * 2 ^ 3 * 2 ^ (ℓ + 1)) ^ 5) * (n ^ (ℓ + 1)) ^ 5 * n ^ 15 := by
          ring
  have h5 : (Q ^ 5 * n) * n ^ 15 ≤
      ((T ^ 2 * ((4 ^ ℓ) ^ 2 * 2 ^ 3 * 2 ^ (ℓ + 1)) ^ 5) * (n ^ (ℓ + 1)) ^ 5) * n ^ 15 := by
    calc (Q ^ 5 * n) * n ^ 15 = Q ^ 5 * n ^ 16 := by ring
      _ ≤ _ := h4
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

/-- Alpöge's statement implies `Erdos935.erdos_935.parts.iii`. -/
theorem fc_erdos_935_parts_iii_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.Erdos935.parts_iii_statement := by
  obtain ⟨T, hT⟩ := abc_quarter h
  intro ℓ hℓ
  set D : ℕ := T ^ 2 * ((4 ^ ℓ) ^ 2 * 2 ^ 3 * 2 ^ (ℓ + 1)) ^ 5
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((D : ℝ) / ε ^ 5)
  refine ⟨N + ℓ, fun n hn ↦ ?_⟩
  have hnl : ℓ ≤ n := by omega
  have hb := key_bound hT hℓ hnl
  set Q := FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : (0 : ℝ) < (n : ℝ) ^ (ℓ + 1) := by positivity
  have hy0 : 0 ≤ (Q : ℝ) / (n : ℝ) ^ (ℓ + 1) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0]
  by_contra hge
  push Not at hge
  -- `y ^ 5 * n ≤ D`
  have hbR : ((Q : ℝ) / (n : ℝ) ^ (ℓ + 1)) ^ 5 * n ≤ D := by
    have hc : ((Q ^ 5 * n : ℕ) : ℝ) ≤ ((D * (n ^ (ℓ + 1)) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at hc
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hc
  have hε5 : ε ^ 5 ≤ ((Q : ℝ) / (n : ℝ) ^ (ℓ + 1)) ^ 5 := pow_le_pow_left₀ hε.le hge 5
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hD : (D : ℝ) < ε ^ 5 * n := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 5)).1 hN
    nlinarith
  nlinarith

end Erdos935Bridge

#print FC.Erdos935.parts_iii_statement
#print axioms Erdos935Bridge.fc_erdos_935_parts_iii_of_alpoge
