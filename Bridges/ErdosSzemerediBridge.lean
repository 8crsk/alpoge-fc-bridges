import Mathlib

/-!
# Bridge: Alpöge's `ErdosSzemeredi.Statement` implies the Formal Conjectures statement of Erdős 52

* `FC.Erdos52`: copy of the statement of `Erdos52.erdos_52` from
  FormalConjectures/ErdosProblems/52.lean (commit dafc97c4), turned into a `def … : Prop`.
* `ErdosSzemeredi`: copy of the definitions and `Statement` from
  statements_only/ErdosSzemeredi.lean.

Two independent proofs, each using one half of `ErdosSzemeredi.Statement` with `d = 1`, `F = ℚ`:
`fc_erdos_52_of_alpoge` uses `ManyTerms` (with `h = 2`), `fc_erdos_52_of_alpoge_threeSets` uses
`ThreeSets` (with `A = B = C`).
-/

namespace FC.Erdos52

open scoped Pointwise

/--
Let $A$ be a finite set of integers. Is it true that for every $\epsilon>0$
$\max( \lvert A+A\rvert,\lvert AA\rvert)\gg_\epsilon \lvert A\rvert^{2-\epsilon}?$
-/
def erdos_52_statement : Prop := ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

end FC.Erdos52

section AlpogeCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

end ErdosSzemeredi

end AlpogeCopy

namespace ErdosSzemerediBridge

open ErdosSzemeredi ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm ErdosSzemeredi.AbcStatement
open scoped Pointwise

/-- The 2-fold sumset of `sums` is the pointwise sumset. -/
theorem sums_two_eq {F : Type} [AddCommMonoid F] [DecidableEq F] (A : Finset F) :
    sums 2 A = A + A := by
  ext x
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_two, Finset.mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

/-- The 2-fold product set of `prods` is the pointwise product set. -/
theorem prods_two_eq {F : Type} [CommMonoid F] [DecidableEq F] (A : Finset F) :
    prods 2 A = A * A := by
  ext x
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Fin.prod_univ_two, Finset.mem_mul]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

/-- Casting `ℤ → ℚ` preserves the sizes of `A`, `A + A` and `A * A`. -/
theorem card_cast (A : Finset ℤ) :
    (A.image (Int.castRingHom ℚ)).card = A.card ∧
    (A.image (Int.castRingHom ℚ) + A.image (Int.castRingHom ℚ)).card = (A + A).card ∧
    (A.image (Int.castRingHom ℚ) * A.image (Int.castRingHom ℚ)).card = (A * A).card := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨Finset.card_image_of_injective _ hinj, ?_, ?_⟩
  · rw [← Finset.image_add, Finset.card_image_of_injective _ hinj]
  · rw [← Finset.image_mul, Finset.card_image_of_injective _ hinj]

/-- The analytic step: a `ManyTerms`-type bound over `ℚ` with `h = 2`, exponent loss
`1 / (n + 1) < ε` and constant `T`, gives the FC bound for finite sets of integers. -/
theorem erdos_52_of_bound (ε : ℝ) (hε1 : ε < 1) (n : ℕ) (hn : 1 / ((n : ℝ) + 1) < ε)
    (T : ℝ) (hT : 0 ≤ T)
    (hMT : ∀ A : Finset ℚ, A.Nonempty → (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) ≤
      T * max ((sums 2 A).card : ℝ) ((prods 2 A).card : ℝ)) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  refine ⟨1 / (T + 1), by positivity, ?_⟩
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]
  · obtain ⟨hcA, hcS, hcP⟩ := card_cast A
    have key := hMT (A.image (Int.castRingHom ℚ)) (hA.image _)
    rw [sums_two_eq, prods_two_eq, hcA, hcS, hcP] at key
    have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hle : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
    have hpos : 0 ≤ (A.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg (by linarith) _
    have hmax0 : (0 : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
      le_max_of_le_left (Nat.cast_nonneg _)
    have key' : (A.card : ℝ) ^ (2 - ε) ≤ T * max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
      hle.trans key
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith

/-- Alpöge's statement (its `ManyTerms` half, with `h = 2`, `d = 1`, `F = ℚ`) implies
`Erdos52.erdos_52`. -/
theorem fc_erdos_52_of_alpoge (h : ErdosSzemeredi.Statement) : FC.Erdos52.erdos_52_statement := by
  intro ε hε hε1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact erdos_52_of_bound ε hε1 n hn _ (Nat.cast_nonneg _) (h.2 2 1 n le_rfl ℚ (by simp))

/-- The analytic step for the `ThreeSets` route: apply it with `A = B = C` equal to the image of
`A \ {0}` in `ℚ` and `N` its size; sets of size at most `2 N₀ + 2` are handled trivially. -/
theorem erdos_52_of_three {decQ : DecidableEq ℚ} (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ)
    (hn : 1 / ((n : ℝ) + 1) < ε) (N₀ : ℕ)
    (hTS : ∀ (A B C : Finset ℚ) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : ℚ) ∉ A →
      (0 : ℚ) ∉ C → A.card ≤ N → B.card ≤ N → C.card ≤ N → N₀ ≤ N →
      ((A.card : ℝ) * (B.card : ℝ)) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < ((A + B).card : ℝ) ∨
      ((A.card : ℝ) * (C.card : ℝ)) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < ((A * C).card : ℝ)) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  have hN₀ : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
  refine ⟨1 / (4 * (2 * (N₀ : ℝ) + 2) ^ 2), by positivity, ?_⟩
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]
  have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have ha0 : (0 : ℝ) < A.card := by linarith
  have hS : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_add_left hA
  have hmax : ((A + A).card : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := le_max_left _ _
  have hpos : 0 ≤ (A.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg ha0.le _
  rw [ge_iff_le, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  generalize hMdef : 2 * (N₀ : ℝ) + 2 = M
  have hM2 : 2 ≤ M := by linarith
  by_cases hsmall : (A.card : ℝ) ≤ M
  · have hp2 : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.rpow_two] at hp2
    have hsq : (A.card : ℝ) ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.2 (h1.trans (hS.trans hmax)))]
  · push Not at hsmall
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have hBc : ((A.erase 0).image (Int.castRingHom ℚ)).card = (A.erase 0).card :=
      Finset.card_image_of_injective _ hinj
    have hA0 : (A.card : ℝ) - 1 ≤ ((A.erase 0).card : ℝ) := by
      have := Finset.pred_card_le_card_erase (s := A) (a := 0)
      have : A.card ≤ (A.erase 0).card + 1 := by omega
      have : (A.card : ℝ) ≤ (A.erase 0).card + 1 := by exact_mod_cast this
      linarith
    generalize hB : (A.erase 0).image (Int.castRingHom ℚ) = B at hBc
    have hm : (N₀ : ℝ) ≤ (B.card : ℝ) := by rw [hBc]; linarith
    have hm' : N₀ ≤ B.card := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ B.card := by rw [hBc]; linarith
    have hmpos : (0 : ℝ) < B.card := by linarith
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hmpos
    have h0B : (0 : ℚ) ∉ B := by
      rw [← hB]
      simp only [Finset.mem_image, Finset.mem_erase]
      rintro ⟨x, ⟨hx0, -⟩, hx⟩
      exact hx0 (by simpa using hx)
    have hsum : (B + B).card ≤ (A + A).card := by
      rw [← hB, ← Finset.image_add, Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card
        (Finset.add_subset_add (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    have hprod : (B * B).card ≤ (A * A).card := by
      rw [← hB, ← Finset.image_mul, Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card
        (Finset.mul_subset_mul (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    have key := hTS B B B B.card hBne hBne hBne h0B h0B le_rfl le_rfl le_rfl hm'
    have hrw : (B.card : ℝ) * B.card * (B.card : ℝ) ^ (-(1 / ((n : ℝ) + 1))) =
        (B.card : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := by
      rw [sub_eq_add_neg, Real.rpow_add hmpos, Real.rpow_two]
      ring
    have hX : (B.card : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) <
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
      rw [← hrw]
      rcases key with k | k
      · exact lt_of_lt_of_le k (le_trans (by exact_mod_cast hsum) (le_max_left _ _))
      · exact lt_of_lt_of_le k (le_trans (by exact_mod_cast hprod) (le_max_right _ _))
    have hY : (B.card : ℝ) ^ (2 - ε) ≤ (B.card : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hhalf : (A.card : ℝ) / 2 ≤ B.card := by rw [hBc]; linarith
    have hZ : ((A.card : ℝ) / 2) ^ (2 - ε) ≤ (B.card : ℝ) ^ (2 - ε) :=
      Real.rpow_le_rpow (by positivity) hhalf (by linarith)
    have hW : ((A.card : ℝ) / 2) ^ (2 - ε) = (A.card : ℝ) ^ (2 - ε) / 2 ^ (2 - ε) :=
      Real.div_rpow ha0.le (by norm_num) _
    have h2 : (2 : ℝ) ^ (2 - ε) ≤ 4 := by
      have h22 : (2 : ℝ) ^ (2 - ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_two] at h22
      linarith
    have h2pos : 0 < (2 : ℝ) ^ (2 - ε) := by positivity
    have h4 : (A.card : ℝ) ^ (2 - ε) ≤ 4 * ((A.card : ℝ) / 2) ^ (2 - ε) := by
      rw [hW, mul_div_assoc', le_div_iff₀ h2pos]
      nlinarith
    have hmax0 : (0 : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by linarith
    nlinarith [mul_nonneg hmax0 (sub_nonneg.2 (show (4 : ℝ) ≤ 4 * M ^ 2 by nlinarith))]

/-- Alpöge's statement (its `ThreeSets` half, with `A = B = C`, `d = 1`, `F = ℚ`) implies
`Erdos52.erdos_52`. An independent second route. -/
theorem fc_erdos_52_of_alpoge_threeSets (h : ErdosSzemeredi.Statement) :
    FC.Erdos52.erdos_52_statement := by
  intro ε hε hε1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact erdos_52_of_three ε hε hε1 n hn _ (h.1 1 n ℚ (by simp))

end ErdosSzemerediBridge

#print FC.Erdos52.erdos_52_statement
#print axioms ErdosSzemerediBridge.fc_erdos_52_of_alpoge
#print axioms ErdosSzemerediBridge.fc_erdos_52_of_alpoge_threeSets
