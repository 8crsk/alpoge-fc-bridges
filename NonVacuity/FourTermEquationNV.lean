import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `FourTermEquation`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `FourTermEquationNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound

end FourTermEquation

-- ===================== sanity suite =====================

namespace FourTermEquationNV

open FourTermEquation FourTermEquation.Arithmetic.PlaneOctic
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open NumberField IsDedekindDomain Height

section Count

variable {F : Type} [Field F] [NumberField F]

/-- `count` is nonnegative (each `log N(v) ≥ 0`). -/
theorem count_nonneg (P : HeightOneSpectrum (𝓞 F) → Prop) : 0 ≤ count P := by
  unfold count
  refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
  have : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem valuation_ne_one_finite (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hv
  change v.valuation F x ≠ 1 at hv
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation F x⁻¹
    have h0 : v.valuation F x ≠ 0 := by simpa using hx
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left; exact h

/-- The `finsum` in `count` (for the predicate used in `HeightLe`) is a genuine finite sum. -/
theorem count_support_finite (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ∑ᶠ (_ : ∃ i, v.valuation F (c i) ≠ 1), Real.log (Ideal.absNorm v.asIdeal)).Finite := by
  refine (Set.finite_iUnion fun i => valuation_ne_one_finite (c i) (hc i)).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hcon
  apply hv
  have : ¬ ∃ i, v.valuation F (c i) ≠ 1 := by
    rintro ⟨i, hi⟩; exact hcon (Set.mem_iUnion.mpr ⟨i, hi⟩)
  classical
  rw [finsum_eq_if, if_neg this]

/-- `HeightLe` holds whenever `logHeight x = 0` (all right-hand terms are nonnegative). -/
theorem heightLe_of_logHeight_eq_zero (n N : ℕ) (c x : Fin 4 → F) (hx : logHeight x = 0) :
    HeightLe n N c x := by
  unfold HeightLe
  rw [hx, mul_zero]
  have h3 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine add_nonneg (logHeight_nonneg _) (add_nonneg ?_ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (count_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end Count

/-! ### Hypotheses satisfiable -/

def c₀ : Fin 4 → ℚ := ![1, 1, 1, -3]

/-- The hypotheses of `OffLines` are satisfiable: `x = (1,1,1,1)`, `c = (1,1,1,-3)`, any `N`. -/
theorem hyps_satisfiable (N : ℕ) : (∀ i, c₀ i ≠ 0) ∧ ∑ i, c₀ i * (1 : Fin 4 → ℚ) i ^ N = 0 ∧
    (∀ i j, i ≠ j → c₀ i * (1 : Fin 4 → ℚ) i ^ N + c₀ j * (1 : Fin 4 → ℚ) j ^ N ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [c₀]
  · simp [c₀, Fin.sum_univ_four]; norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [c₀] <;> norm_num

/-- ... and the conclusion holds at that point. -/
theorem conclusion_at_trivial_point (N : ℕ) : HeightLe 29 N c₀ (1 : Fin 4 → ℚ) :=
  heightLe_of_logHeight_eq_zero 29 N c₀ 1 logHeight_one

/-! ### Teeth: the "no vanishing two-term subsum" hypothesis is essential -/

/-- Without the hypothesis `c i x_i^N + c j x_j^N ≠ 0`, the statement is false: for `N = 7`,
`c = (1,1,1,1)`, `x = (t, -t, 1, -1)` solves the equation and has height `log t → ∞`. -/
theorem pair_condition_needed : ¬ (∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 →
    ∀ c x : Fin 4 → F, (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → HeightLe 29 N c x) := by
  intro h
  obtain ⟨t, ht1, htA⟩ : ∃ t : ℕ, 1 ≤ t ∧
      ((ack 13 (Module.finrank ℚ ℚ + 29) : ℕ) : ℝ) < Real.log t := by
    refine ⟨⌈Real.exp (ack 13 (Module.finrank ℚ ℚ + 29) : ℕ)⌉₊ + 1, by omega, ?_⟩
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  set x' : Fin 4 → ℤ := ![(t : ℤ), -(t : ℤ), 1, -1] with hx'
  have hsum : ∑ i, (1 : Fin 4 → ℚ) i * (((↑) : ℤ → ℚ) ∘ x') i ^ 7 = 0 := by
    simp [Fin.sum_univ_four, x'] <;> ring
  have H := h ℚ 7 le_rfl (by norm_num) 1 (((↑) : ℤ → ℚ) ∘ x') (fun _ => one_ne_zero) hsum
  unfold HeightLe at H
  generalize ((ack 13 28 : ℕ) : ℝ) = B at H
  generalize ((ack 13 (Module.finrank ℚ ℚ + 29) : ℕ) : ℝ) = A at H htA
  have hgcd : Finset.univ.gcd x' = 1 := by
    have hd : Finset.univ.gcd x' ∣ x' 2 := Finset.gcd_dvd (Finset.mem_univ 2)
    have h2 : x' 2 = 1 := rfl
    rw [h2] at hd
    exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) hd
  have hcount : count (fun v : HeightOneSpectrum (𝓞 ℚ) => ∃ i, v.valuation ℚ ((1 : Fin 4 → ℚ) i) ≠ 1) = 0 := by
    unfold count
    classical
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have : ¬ ∃ i, v.valuation ℚ ((1 : Fin 4 → ℚ) i) ≠ 1 := by simp
    rw [finsum_eq_if, if_neg this]
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd, inv_one, logHeight_one, NumberField.discr_rat,
    hcount] at H
  have hle : (t : ℝ) ≤ ((⨆ i, |x' i| : ℤ) : ℝ) := by
    have := le_ciSup (Finite.bddAbove_range fun i => |x' i|) 0
    have h0 : |x' 0| = (t : ℤ) := by simp [x']
    rw [h0] at this
    exact_mod_cast this
  have hlog : Real.log t ≤ Real.log ((⨆ i, |x' i| : ℤ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast ht1) hle
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht1)
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_zero, zero_add] at H
  push_cast at H
  linarith

end FourTermEquationNV

#print axioms FourTermEquationNV.count_nonneg
#print axioms FourTermEquationNV.valuation_ne_one_finite
#print axioms FourTermEquationNV.count_support_finite
#print axioms FourTermEquationNV.heightLe_of_logHeight_eq_zero
#print axioms FourTermEquationNV.hyps_satisfiable
#print axioms FourTermEquationNV.conclusion_at_trivial_point
#print axioms FourTermEquationNV.pair_condition_needed
