import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `PolynomialValues`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `PolynomialValuesNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace PolynomialValues

namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) → LandauFew f

end Arithmetic.Deduction.BinaryValues

namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues

def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

end Arithmetic.Deduction.SectorPacking

namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction.BinaryValues Arithmetic.Deduction.SectorPacking

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

end Arithmetic.Deduction.AnySector

def FewValues : Prop :=
  Arithmetic.Deduction.BinaryValues.FewIfBelow

def Sectors : Prop :=
  Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking

def Statement : Prop :=
  FewValues ∧ Sectors

end PolynomialValues

-- ===================== sanity suite =====================

namespace PolynomialValuesNV

open PolynomialValues PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.SectorPacking PolynomialValues.Arithmetic.Deduction.AnySector
open MvPolynomial Real

/-! ### `FewIfBelow`: evaluation, satisfiable hypothesis, teeth -/

theorem integerEvaluation_X0 (z : ℤ × ℤ) : integerEvaluation (X 0) z = z.1 := by
  simp [integerEvaluation, evaluation]

theorem integerEvaluation_sumsq (z : ℤ × ℤ) :
    integerEvaluation (X 0 ^ 2 + X 1 ^ 2) z = (z.1 : ℚ) ^ 2 + (z.2 : ℚ) ^ 2 := by
  simp [integerEvaluation, evaluation]

/-- Hypothesis of `FewIfBelow` satisfiable: `x² + y²` (Landau's case) is bounded below on `ℤ²`. -/
theorem sumsq_bddBelow : BddBelow (Set.range (integerEvaluation (X 0 ^ 2 + X 1 ^ 2))) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; rw [integerEvaluation_sumsq]; positivity⟩

theorem sqrt_log_le (N : ℝ) (hN : 2 ≤ N) : Real.sqrt (Real.log N) ≤ N := by
  have h1 : Real.log N ≤ N ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    nlinarith
  calc Real.sqrt (Real.log N) ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt h1
    _ = N := Real.sqrt_sq (by linarith)

/-- `LandauFew` holds for constant polynomials (positive instance of the conclusion). -/
theorem landauFew_C (q : ℚ) : LandauFew (C q) := by
  refine ⟨1, fun N hN T hT => ?_⟩
  have hsub : T ⊆ {q} := fun r hr => by
    obtain ⟨⟨z, hz⟩, -⟩ := hT r hr
    simp [integerEvaluation, evaluation] at hz
    simp [← hz]
  have hcard : (T.card : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hpos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have : 1 ≤ 1 * N / Real.sqrt (Real.log N) := by
    rw [one_mul, le_div_iff₀ hpos, one_mul]; exact sqrt_log_le N hN
  linarith

/-- Teeth: `X 0` is not bounded below on `ℤ²` ... -/
theorem not_bddBelow_X0 : ¬ BddBelow (Set.range (integerEvaluation (X 0))) := by
  rintro ⟨b, hb⟩
  have := hb ⟨(⌊b⌋ - 1, 0), rfl⟩
  rw [integerEvaluation_X0] at this
  have h2 := Int.floor_le b
  push_cast at this
  linarith

/-- ... and indeed `LandauFew (X 0)` fails (it takes `≍ N` values up to `N`), so the
bounded-below hypothesis of `FewIfBelow` is essential. -/
theorem not_landauFew_X0 : ¬ LandauFew (X 0) := by
  rintro ⟨C, hC⟩
  set N : ℕ := ⌈Real.exp (C ^ 2)⌉₊ + 2 with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.exp (C ^ 2)⌉₊]
  have hlog : C ^ 2 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith), hNdef]
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have hs : |C| < Real.sqrt (Real.log N) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg C) hlog
  have hspos : 0 < Real.sqrt (Real.log N) := lt_of_le_of_lt (abs_nonneg C) hs
  let T : Finset ℚ := (Finset.range (N + 1)).image (fun n : ℕ => (n : ℚ))
  have hT : ∀ r ∈ T, r ∈ Set.range (integerEvaluation (X 0)) ∧ |(r : ℝ)| ≤ (N : ℝ) := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨⟨((n : ℤ), 0), by rw [integerEvaluation_X0]; push_cast; rfl⟩, ?_⟩
    have : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast this
  have hcard : T.card = N + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have H := hC N hN2 T hT
  rw [hcard] at H
  have h1 : C * N / Real.sqrt (Real.log N) ≤ N := by
    rw [div_le_iff₀ hspos]
    have : C ≤ Real.sqrt (Real.log N) := (le_abs_self C).trans hs.le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  push_cast at H
  linarith

/-! ### Sector statements: the bijection hypothesis is satisfiable (Cantor-type polynomial) -/

/-- Triangular numbers. -/
def tri : ℕ → ℕ
  | 0 => 0
  | a + 1 => tri a + (a + 1)

theorem two_mul_tri (a : ℕ) : 2 * tri a = a * (a + 1) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [tri]; rw [mul_add, ih]; ring

theorem tri_cast (a : ℕ) : (tri a : ℝ) = 1 / 2 * a * (a + 1) := by
  have h : (2 : ℝ) * tri a = a * (a + 1) := by exact_mod_cast two_mul_tri a
  linear_combination (1 / 2 : ℝ) * h

theorem tri_le_of_lt {a a' : ℕ} (h : a < a') : tri a + a + 1 ≤ tri a' := by
  induction a' with
  | zero => omega
  | succ a' ih =>
    simp only [tri]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have := ih h; omega
    · subst h; omega

theorem tri_inj {a b a' b' : ℕ} (hb : b ≤ a) (hb' : b' ≤ a') (h : tri a + b = tri a' + b') :
    a = a' ∧ b = b' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have := tri_le_of_lt hlt; omega
  · subst heq; omega
  · have := tri_le_of_lt hgt; omega

theorem tri_surj (n : ℕ) : ∃ a b, b ≤ a ∧ tri a + b = n := by
  induction n with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hb, rfl⟩ := ih
    rcases Nat.lt_or_ge b a with h | h
    · exact ⟨a, b + 1, h, by omega⟩
    · exact ⟨a + 1, 0, Nat.zero_le _, by simp only [tri]; omega⟩

/-- The Cantor-type polynomial `x(x+1)/2 + y`, a bijection from the triangle `0 ≤ y ≤ x` onto `ℕ`. -/
noncomputable def cantorTri : MvPolynomial (Fin 2) ℝ := C (1 / 2) * X 0 * (X 0 + 1) + X 1

theorem eval_cantorTri (a b : ℕ) : eval ![(a : ℝ), (b : ℝ)] cantorTri = ((tri a + b : ℕ) : ℝ) := by
  simp [cantorTri, tri_cast] <;> ring

/-- Hypotheses of `SectorPacking` satisfiable: `α = 1`, `f = cantorTri`. -/
theorem sectorPacking_hyps : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] cantorTri)
    {z | (z.2 : ℝ) ≤ 1 * z.1} (Set.range (Nat.cast : ℕ → ℝ)) := by
  refine ⟨fun z _ => ⟨tri z.1 + z.2, (eval_cantorTri z.1 z.2).symm⟩, fun z hz w hw hzw => ?_,
    fun r ⟨n, hn⟩ => ?_⟩
  · have hz' : z.2 ≤ z.1 := by
      have : (z.2 : ℝ) ≤ 1 * z.1 := hz
      exact_mod_cast (by linarith : (z.2 : ℝ) ≤ z.1)
    have hw' : w.2 ≤ w.1 := by
      have : (w.2 : ℝ) ≤ 1 * w.1 := hw
      exact_mod_cast (by linarith : (w.2 : ℝ) ≤ w.1)
    have hzw' : eval ![(z.1 : ℝ), (z.2 : ℝ)] cantorTri = eval ![(w.1 : ℝ), (w.2 : ℝ)] cantorTri := hzw
    rw [eval_cantorTri, eval_cantorTri] at hzw'
    obtain ⟨h1, h2⟩ := tri_inj hz' hw' (by exact_mod_cast hzw')
    exact Prod.ext h1 h2
  · obtain ⟨a, b, hb, rfl⟩ := tri_surj n
    refine ⟨(a, b), ?_, (eval_cantorTri a b).trans hn⟩
    show ((b : ℕ) : ℝ) ≤ 1 * (a : ℝ)
    rw [one_mul]; exact_mod_cast hb

/-- Polar sectors: `sector 0 (π/4)` is the triangle `0 ≤ y ≤ x`. -/
theorem mem_sector_iff (a b : ℝ) : (a, b) ∈ sector 0 (π / 4) ↔ 0 ≤ b ∧ b ≤ a := by
  constructor
  · rintro ⟨r, θ, hr, h0, h1, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hsc : Real.sin θ ≤ Real.cos θ := by
      have e1 : Real.sin θ ≤ Real.sin (π / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
      have e2 : Real.cos (π / 4) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
      rw [Real.sin_pi_div_four] at e1; rw [Real.cos_pi_div_four] at e2; linarith
    exact ⟨mul_nonneg hr hs, mul_le_mul_of_nonneg_left hsc hr⟩
  · rintro ⟨hb, hba⟩
    set z : ℂ := ⟨a, b⟩ with hzdef
    refine ⟨‖z‖, Complex.arg z, norm_nonneg _, Complex.arg_nonneg_iff.mpr hb, ?_, ?_⟩
    · by_contra hlt
      push_neg at hlt
      have ha : 0 ≤ a := hb.trans hba
      have hle : Complex.arg z ≤ π / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl ha)
      have hz : z ≠ 0 := by
        intro h0; rw [h0, Complex.arg_zero] at hlt; linarith [Real.pi_pos]
      have hc : Real.cos (Complex.arg z) < Real.sin (Complex.arg z) := by
        have e1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) hlt
        have e2 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hlt
        rw [Real.cos_pi_div_four] at e1; rw [Real.sin_pi_div_four] at e2; linarith
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have key : ‖z‖ * Real.cos (Complex.arg z) < ‖z‖ * Real.sin (Complex.arg z) :=
        mul_lt_mul_of_pos_left hc hn
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg] at key
      have : a < b := key
      linarith
    · rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- Hypotheses of `DegreeTwo` satisfiable: `s = 0 < t = π/4`, `f = cantorTri`. -/
theorem degreeTwo_hyps : Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] cantorTri)
    {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector 0 (π / 4)} (Set.range (Nat.cast : ℕ → ℝ)) := by
  have hdom : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector 0 (π / 4) ↔
      ∃ a b : ℕ, b ≤ a ∧ z = ((a : ℤ), (b : ℤ)) := by
    intro z
    rw [mem_sector_iff]
    constructor
    · rintro ⟨hb, hba⟩
      have hb' : 0 ≤ z.2 := by exact_mod_cast hb
      have hba' : z.2 ≤ z.1 := by exact_mod_cast hba
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hb'.trans hba')
      obtain ⟨b, hb2⟩ := Int.eq_ofNat_of_zero_le hb'
      exact ⟨a, b, by omega, Prod.ext ha hb2⟩
    · rintro ⟨a, b, hab, rfl⟩
      simp only [Int.cast_natCast]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hab⟩
  have hval : ∀ a b : ℕ, eval ![(((a : ℤ) : ℝ)), (((b : ℤ) : ℝ))] cantorTri = ((tri a + b : ℕ) : ℝ) := by
    intro a b; simp only [Int.cast_natCast]; exact eval_cantorTri a b
  refine ⟨?_, ?_, ?_⟩
  · rintro z hz
    obtain ⟨a, b, -, rfl⟩ := (hdom z).mp hz
    exact ⟨tri a + b, (hval a b).symm⟩
  · rintro z hz w hw hzw
    obtain ⟨a, b, hab, rfl⟩ := (hdom z).mp hz
    obtain ⟨a', b', hab', rfl⟩ := (hdom w).mp hw
    have hzw' : eval ![(((a : ℤ) : ℝ)), (((b : ℤ) : ℝ))] cantorTri =
        eval ![(((a' : ℤ) : ℝ)), (((b' : ℤ) : ℝ))] cantorTri := hzw
    rw [hval, hval] at hzw'
    obtain ⟨h1, h2⟩ := tri_inj hab hab' (by exact_mod_cast hzw')
    subst h1; subst h2; rfl
  · rintro r ⟨n, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := tri_surj n
    exact ⟨((a : ℤ), (b : ℤ)), (hdom _).mpr ⟨a, b, hab, rfl⟩, hval a b⟩

end PolynomialValuesNV

#print axioms PolynomialValuesNV.integerEvaluation_X0
#print axioms PolynomialValuesNV.integerEvaluation_sumsq
#print axioms PolynomialValuesNV.sumsq_bddBelow
#print axioms PolynomialValuesNV.landauFew_C
#print axioms PolynomialValuesNV.not_bddBelow_X0
#print axioms PolynomialValuesNV.not_landauFew_X0
#print axioms PolynomialValuesNV.tri_inj
#print axioms PolynomialValuesNV.tri_surj
#print axioms PolynomialValuesNV.eval_cantorTri
#print axioms PolynomialValuesNV.sectorPacking_hyps
#print axioms PolynomialValuesNV.mem_sector_iff
#print axioms PolynomialValuesNV.degreeTwo_hyps
