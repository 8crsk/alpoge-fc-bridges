import Mathlib

/-!
# Semantic Audit Checks for `AbcA` Bridges (`C3`)

Machine-checked equivalences verifying that the Formal Conjectures encodings in `Erdos936` and
`FermatCatalanConjecture` match standard mathematical formulations.
-/

open Filter
open scoped Function

namespace C3SemAudit

/-- FC's `Nat.Full` and `Nat.Powerful` (`FormalConjecturesForMathlib/Data/Nat/Full.lean`). -/
def Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n
abbrev Powerful : ℕ → Prop := Full 2

/-- FC's `EventuallyNotPowerful` (`FormalConjectures/ErdosProblems/936.lean`). -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ Powerful (a n))

/-- 1. `EventuallyNotPowerful a` is logically equivalent to `{n : ℕ | Powerful (a n)}.Finite`. -/
theorem eventuallyNotPowerful_iff_finite (a : ℕ → ℕ) :
    EventuallyNotPowerful a ↔ {n : ℕ | Powerful (a n)}.Finite := by
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine (Set.finite_Iio N).subset fun n hn ↦ ?_
    simp only [Set.mem_Iio]
    by_contra hge
    exact hN n (le_of_not_gt hge) hn
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn hp ↦ ?_⟩
    have hle : n ≤ N := hN hp
    omega

/-- 2. Both `0` and `1` satisfy FC's `Powerful`, while for `n ≥ 2`, `Powerful n` agrees with
`∀ p, p.Prime → p ∣ n → p^2 ∣ n`. -/
theorem powerful_zero : Powerful 0 := by simp [Powerful, Full]
theorem powerful_one : Powerful 1 := by simp [Powerful, Full]

theorem powerful_iff_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    Powerful m ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m := by
  unfold Powerful Full
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.2 ⟨hp, hdvd, by omega⟩)
  · intro h p hp
    rcases Nat.mem_primeFactors.1 hp with ⟨hp', hdvd, _⟩
    exact h p hp' hdvd

/-- 3. In `FermatCatalanSet'`, index-pairwise coprimality `(({0,1,2} : Set (Fin 6)).Pairwise
(Nat.Coprime on f))` is strictly equivalent to pairwise coprimality of `(f 0, f 1, f 2)`. -/
theorem fc_pairwise_iff (f : Fin 6 → ℕ) :
    (({0, 1, 2} : Set (Fin 6)).Pairwise (Nat.Coprime on f)) ↔
      Nat.Coprime (f 0) (f 1) ∧ Nat.Coprime (f 0) (f 2) ∧ Nat.Coprime (f 1) (f 2) := by
  constructor
  · intro h
    refine ⟨h (by simp) (by simp) (by decide),
            h (by simp) (by simp) (by decide),
            h (by simp) (by simp) (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ i hi j hj hij
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | exact (hij rfl).elim | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

/-- 4. On the Fermat–Catalan equation `(f 0)^(f 3) + (f 1)^(f 4) = (f 2)^(f 5)` with positive
exponents, FC's index-pairwise coprimality, mutual coprimality `gcd(a, gcd(b, c)) = 1`, and single
pair coprimality `Coprime a b` are all equivalent. -/
theorem fc_coprime_tfae (f : Fin 6 → ℕ)
    (hm : 0 < f 3) (hn : 0 < f 4) (hk : 0 < f 5)
    (heq : f 0 ^ f 3 + f 1 ^ f 4 = f 2 ^ f 5) :
    ((({0, 1, 2} : Set (Fin 6)).Pairwise (Nat.Coprime on f)) ↔
      Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) = 1) ∧
    (Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) = 1 ↔ Nat.Coprime (f 0) (f 1)) := by
  have hab_to_all : Nat.Coprime (f 0) (f 1) →
      Nat.Coprime (f 0) (f 2) ∧ Nat.Coprime (f 1) (f 2) := by
    intro hab
    constructor
    · by_contra hnc
      obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      have hpam : p ∣ f 0 ^ f 3 := dvd_pow hpa hm.ne'
      have hpck : p ∣ f 2 ^ f 5 := dvd_pow hpc hk.ne'
      have hpbn : p ∣ f 1 ^ f 4 := by
        have : f 1 ^ f 4 = f 2 ^ f 5 - f 0 ^ f 3 := by omega
        rw [this]
        exact Nat.dvd_sub hpck hpam
      have hpb : p ∣ f 1 := hp.dvd_of_dvd_pow hpbn
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpa, hpb⟩ hab
    · by_contra hnc
      obtain ⟨p, hp, hpb, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      have hpbn : p ∣ f 1 ^ f 4 := dvd_pow hpb hn.ne'
      have hpck : p ∣ f 2 ^ f 5 := dvd_pow hpc hk.ne'
      have hpam : p ∣ f 0 ^ f 3 := by
        have : f 0 ^ f 3 = f 2 ^ f 5 - f 1 ^ f 4 := by omega
        rw [this]
        exact Nat.dvd_sub hpck hpbn
      have hpa : p ∣ f 0 := hp.dvd_of_dvd_pow hpam
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpa, hpb⟩ hab
  have hmut_to_ab : Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) = 1 → Nat.Coprime (f 0) (f 1) := by
    intro hmut
    by_contra hnc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
    have hpck : p ∣ f 2 ^ f 5 := by
      rw [← heq]
      exact dvd_add (dvd_pow hpa hm.ne') (dvd_pow hpb hn.ne')
    have hpc : p ∣ f 2 := hp.dvd_of_dvd_pow hpck
    have hpg : p ∣ Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) :=
      Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hpc)
    rw [hmut] at hpg
    exact hp.not_dvd_one hpg
  rw [fc_pairwise_iff]
  refine ⟨⟨?_, ?_⟩, ⟨hmut_to_ab, ?_⟩⟩
  · rintro ⟨h01, _, _⟩
    have h1 : Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) ∣ Nat.gcd (f 0) (f 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    rw [h01.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1
  · intro hmut
    have h01 := hmut_to_ab hmut
    exact ⟨h01, (hab_to_all h01).1, (hab_to_all h01).2⟩
  · intro h01
    have h1 : Nat.gcd (f 0) (Nat.gcd (f 1) (f 2)) ∣ Nat.gcd (f 0) (f 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    rw [h01.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1

/-- 5. Counterexample showing the set-collapse defect in `{a, b, c}.Pairwise Nat.Coprime` (as used
in `darmon_granville`, NOT in `FermatCatalanSet'`): `(2, 2, 2)` with `(3, 3, 4)` satisfies
`2^3 + 2^3 = 2^4` and `({2, 2, 2} : Set ℕ).Pairwise Nat.Coprime`, whereas `FermatCatalanSet'`
correctly rejects it. -/
theorem set_pairwise_collapse_defect :
    2 ^ 3 + 2 ^ 3 = 2 ^ 4 ∧
    (({2, 2, 2} : Set ℕ).Pairwise Nat.Coprime) ∧
    ¬ (({0, 1, 2} : Set (Fin 6)).Pairwise (Nat.Coprime on (fun _ => 2))) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [Set.pairwise_singleton]
  · rw [fc_pairwise_iff]
    decide

end C3SemAudit

#print axioms C3SemAudit.eventuallyNotPowerful_iff_finite
#print axioms C3SemAudit.fc_coprime_tfae
#print axioms C3SemAudit.set_pairwise_collapse_defect
