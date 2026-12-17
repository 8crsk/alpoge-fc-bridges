import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `MordellPlaneCurves`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `MordellPlaneCurvesNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace MordellPlaneCurves

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

end

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module

open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

namespace ExplicitBounds.CurveHeights

open NumberField Module Arithmetic AbcStatement

def mordell_height_max_le : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (absoluteLogHeight x) (absoluteLogHeight y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

end ExplicitBounds.CurveHeights

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le

end MordellPlaneCurves

-- ===================== sanity suite =====================

namespace MordellPlaneCurvesNV

open MordellPlaneCurves MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.ExplicitBounds.CurveHeights NumberField

/-! ### `Place` / `Genus`: a vacuous case, excluded by the transcendence clause -/

/-- `Q̄` itself has no places (a valuation trivial on `Q̄ˣ` is not surjective onto `ℤᵐ⁰`). -/
theorem place_algebraicNumbers_isEmpty : IsEmpty (Place AlgebraicNumbers) := by
  constructor
  rintro ⟨v, hsurj, htriv⟩
  obtain ⟨a, ha⟩ := hsurj (WithZero.exp 1)
  by_cases h0 : a = 0
  · rw [h0, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  · have h1 : v a = 1 := htriv a h0
    rw [h1] at ha
    exact one_ne_zero (WithZero.exp_eq_one.mp ha.symm)

/-- **Junk (benign).** `Genus Q̄ g` holds for *every* `g`, vacuously: there are no places, so no
divisor has degree `≥ 1`. `HasLargeHeight` excludes this case by demanding an `x` transcendental
over `Q̄` (see `not_transcendental_self`). -/
theorem genus_algebraicNumbers (g : ℕ) : Genus AlgebraicNumbers g := by
  haveI := place_algebraicNumbers_isEmpty
  refine ⟨1, fun D hD => ?_⟩
  have : D = 0 := Subsingleton.elim _ _
  subst this
  simp at hD

theorem not_transcendental_self (x : AlgebraicNumbers) : ¬ Transcendental AlgebraicNumbers x :=
  fun h => h (isAlgebraic_algebraMap x)

/-! ### The coefficient bound `η` and the heights -/

/-- The hypothesis `hη` forces `η ≥ 0` (monomials outside the support have coefficient `0`). -/
theorem eta_nonneg {K : Type} [Field K] [NumberField K] (G : MvPolynomial (Fin 2) K) (η : ℝ)
    (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) : 0 ≤ η := by
  have hm : G.coeff (Finsupp.single 0 (G.totalDegree + 1)) = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    rw [Finsupp.support_single_ne_zero _ (Nat.succ_ne_zero _), Finset.sum_singleton,
      Finsupp.single_eq_same]
    omega
  have := hη (Finsupp.single 0 (G.totalDegree + 1))
  rwa [hm, absoluteLogHeight, Height.logHeight₁_zero, zero_div] at this

/-- `absoluteLogHeight` evaluates as intended on `ℚ`. -/
theorem absoluteLogHeight_rat (q : ℚ) :
    absoluteLogHeight q = Real.log (max q.num.natAbs q.den : ℕ) := by
  rw [absoluteLogHeight, Rat.logHeight₁_eq_log_max, Module.finrank_self, Nat.cast_one, div_one]

theorem absoluteLogHeight_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end MordellPlaneCurvesNV

#print axioms MordellPlaneCurvesNV.place_algebraicNumbers_isEmpty
#print axioms MordellPlaneCurvesNV.genus_algebraicNumbers
#print axioms MordellPlaneCurvesNV.not_transcendental_self
#print axioms MordellPlaneCurvesNV.eta_nonneg
#print axioms MordellPlaneCurvesNV.absoluteLogHeight_rat
#print axioms MordellPlaneCurvesNV.absoluteLogHeight_nonneg
