import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `AbcInequalityFields`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `AbcInequalityFieldsNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityFields

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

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

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

end AbcStatement

end

section

namespace AbcStatement

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement

end

namespace Arithmetic.FixedDegree

open AbcStatement NumberField

def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

end Arithmetic.FixedDegree

namespace Arithmetic.AllDegreesForm.BoundedDegree

open NumberField Module AbcStatement

def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree

def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree

end AbcInequalityFields

-- ===================== sanity suite =====================

namespace AbcInequalityFieldsNV

open AbcInequalityFields AbcInequalityFields.AbcStatement
open NumberField IsDedekindDomain Height

/-! ### Elaboration checks -/

/-- `ε = 1 / (n + 1)` is real division (not truncated `ℕ` division, which would give `ε = 0`). -/
theorem sharpInequalityAllDegrees_unfold : SharpInequalityAllDegrees ↔ ∀ d n : ℕ,
    SharpInequalityAt d (1 / ((n : ℝ) + 1))
      ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) := Iff.rfl

theorem sharpInequalityAt_unfold (d : ℕ) (ε C : ℝ) : SharpInequalityAt d ε C ↔
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      logHeight₁ x / Module.finrank ℚ F ≤
        (1 + ε) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / d) + C := Iff.rfl

theorem tower_two (x : ℕ) : tower 2 x = 2 ^ 2 ^ x := rfl

/-! ### The heights and radicals are genuine (no junk `finsum`) -/

section Radical

variable {F : Type} [Field F] [NumberField F]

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

/-- For `x ≠ 0, 1` the `finsum` defining `logarithmicRadical x` has finite support. -/
theorem logarithmicRadical_support_finite (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)).Finite := by
  refine ((valuation_ne_one_finite x hx0).union
    (valuation_ne_one_finite (x - 1) (sub_ne_zero.mpr hx1))).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hcon
  apply hv
  have : ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
    rintro (h | h)
    · exact hcon (Or.inl h)
    · exact hcon (Or.inr h)
  classical
  rw [finsum_eq_if, if_neg this]

theorem logarithmicRadical_nonneg (x : F) : 0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  have : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem absoluteLogHeight_nonneg (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end Radical

/-- `absoluteLogHeight` evaluates as intended on `ℚ`: `h(n) = log n`. -/
theorem absoluteLogHeight_natCast (n : ℕ) [NeZero n] : absoluteLogHeight (n : ℚ) = Real.log n := by
  rw [absoluteLogHeight, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]

/-- `absoluteLogHeight` on `ℚ` is `log max(|num|, den)`. -/
theorem absoluteLogHeight_rat (q : ℚ) :
    absoluteLogHeight q = Real.log (max q.num.natAbs q.den : ℕ) := by
  rw [absoluteLogHeight, Rat.logHeight₁_eq_log_max, Module.finrank_self, Nat.cast_one, div_one]

/-- The hypotheses of `SharpInequalityAt 1` are satisfiable (`F = ℚ`, `x = 2`). -/
theorem hyps_satisfiable : Module.finrank ℚ ℚ = 1 ∧ (2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 1 :=
  ⟨Module.finrank_self ℚ, by norm_num, by norm_num⟩

/-- `SharpInequalityAt` is monotone in `C`. -/
theorem sharpInequalityAt_mono {d : ℕ} {ε C C' : ℝ} (hC : C ≤ C') (h : SharpInequalityAt d ε C) :
    SharpInequalityAt d ε C' := fun F _ _ hd x hx0 hx1 => (h F hd x hx0 hx1).trans (by linarith)

end AbcInequalityFieldsNV

#print axioms AbcInequalityFieldsNV.sharpInequalityAllDegrees_unfold
#print axioms AbcInequalityFieldsNV.sharpInequalityAt_unfold
#print axioms AbcInequalityFieldsNV.tower_two
#print axioms AbcInequalityFieldsNV.valuation_ne_one_finite
#print axioms AbcInequalityFieldsNV.logarithmicRadical_support_finite
#print axioms AbcInequalityFieldsNV.logarithmicRadical_nonneg
#print axioms AbcInequalityFieldsNV.absoluteLogHeight_nonneg
#print axioms AbcInequalityFieldsNV.log_abs_discr_nonneg
#print axioms AbcInequalityFieldsNV.absoluteLogHeight_natCast
#print axioms AbcInequalityFieldsNV.absoluteLogHeight_rat
#print axioms AbcInequalityFieldsNV.hyps_satisfiable
#print axioms AbcInequalityFieldsNV.sharpInequalityAt_mono
