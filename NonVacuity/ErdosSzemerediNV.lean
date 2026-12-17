import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `ErdosSzemeredi`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `ErdosSzemerediNV`.
-/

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

-- ===================== sanity suite =====================

namespace ErdosSzemerediNV

open ErdosSzemeredi ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open Finset
open scoped Pointwise

/-- Definition-equivalence: `sums 2 A` is the pointwise sumset `A + A`. -/
theorem sums_two_eq {F : Type} [AddCommMonoid F] [DecidableEq F] (A : Finset F) :
    sums 2 A = A + A := by
  ext x
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

/-- Definition-equivalence: `prods 2 A` is the pointwise product set `A * A`. -/
theorem prods_two_eq {F : Type} [CommMonoid F] [DecidableEq F] (A : Finset F) :
    prods 2 A = A * A := by
  ext x
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_mul, Fin.prod_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

theorem sums_two_example : sums 2 ({1, 2} : Finset ℕ) = {2, 3, 4} := by
  rw [sums_two_eq]; decide

theorem prods_two_example : prods 2 ({1, 2} : Finset ℕ) = {1, 2, 4} := by
  rw [prods_two_eq]; decide

/-- The hypotheses of `SumProductWith` are satisfiable (`F = ℚ`, `A = B = C = {1}`, any `N ≥ 1`). -/
theorem sumProduct_hyps (N : ℕ) (hN : 1 ≤ N) :
    Module.finrank ℚ ℚ ≤ 1 ∧ ({1} : Finset ℚ).Nonempty ∧ (0 : ℚ) ∉ ({1} : Finset ℚ) ∧
      #({1} : Finset ℚ) ≤ N := by
  refine ⟨by simp, by simp, by simp, by simpa using hN⟩

/-- Teeth: `SumProductWith` with threshold `N₀ = 1` is false (singletons with `N = 1`). -/
theorem not_sumProductWith_one : ¬ SumProductWith fun _ _ => 1 := by
  intro h
  have := h 1 0 ℚ (by simp) {1} {1} {1} 1 (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) le_rfl
  simp at this

/-- Teeth: `ManyFoldWith` with constant `c = 0` is false. -/
theorem not_manyFoldWith_zero : ¬ ManyFoldWith fun _ _ _ => 0 := by
  intro h
  have := h 2 1 0 le_rfl ℚ (by simp) {1} (by simp)
  norm_num at this

end ErdosSzemerediNV

#print axioms ErdosSzemerediNV.sums_two_eq
#print axioms ErdosSzemerediNV.prods_two_eq
#print axioms ErdosSzemerediNV.sums_two_example
#print axioms ErdosSzemerediNV.prods_two_example
#print axioms ErdosSzemerediNV.sumProduct_hyps
#print axioms ErdosSzemerediNV.not_sumProductWith_one
#print axioms ErdosSzemerediNV.not_manyFoldWith_zero
