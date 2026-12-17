import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `SzpiroConjecture`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `SzpiroConjectureNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SzpiroConjecture

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.ExplicitConstantsForm

open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

end Arithmetic.ExplicitConstantsForm

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

section NumberFieldReduction

variable {F : Type} [Field F] [NumberField F]

end NumberFieldReduction

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72

end Corollaries

namespace Corollaries.ConductorCount

open WeierstrassCurve

inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

end Corollaries.ConductorCount

namespace Corollaries

open AbcStatement Real Module NumberField Height UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

end Corollaries

def OverField : Prop :=
  Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)

def ConstantComputable : Prop :=
  Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)

open AbcStatement Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12

def Statement : Prop :=
  OverField ∧
  ConstantComputable ∧
  OverRationals

end SzpiroConjecture

-- ===================== sanity suite =====================

namespace SzpiroConjectureNV

open SzpiroConjecture SzpiroConjecture.Corollaries SzpiroConjecture.Corollaries.ConductorCount
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

/-! ### Elaboration checks -/

/-- `OverRationals` uses the real exponent `ε = 1 / (n + 6)`. -/
theorem overRationals_unfold : OverRationals ↔
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / (((n + 5 : ℕ) : ℝ) + 1))
      (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5)) (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := Iff.rfl

/-- In `OverRationals`, the exponent `1 / (2 (1 - 5ε))` of `sizeRoot` is positive (no junk `rpow`). -/
theorem sizeRoot_exponent_pos (n : ℕ) : 0 < 1 - 5 * (1 / (((n + 5 : ℕ) : ℝ) + 1)) := by
  have h : (6 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) + 1 := by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h2 : 1 / (((n + 5 : ℕ) : ℝ) + 1) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h
  linarith

/-! ### A concrete globally minimal curve: `37a1 : y² + y = x³ - x` -/

def W37 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

theorem W37_Δ : W37.Δ = 37 := by decide

theorem W37_c₄ : W37.c₄ = 48 := by decide

theorem W37_Δ_ne_zero : W37.Δ ≠ 0 := by rw [W37_Δ]; norm_num

/-- `IsGloballyMinimal` is satisfiable: `37a1` is globally minimal (its discriminant `37` is
12th-power free, and integral models have discriminant `u⁻¹²·37 ∈ ℤ`). -/
theorem W37_isGloballyMinimal : IsGloballyMinimal W37 := by
  intro C W' h
  have hΔ := congrArg WeierstrassCurve.Δ h
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, W37_Δ] at hΔ
  set w : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hwdef
  have hw : ((W'.Δ : ℤ) : ℚ) = w ^ 12 * 37 := by simpa using hΔ
  have hw0 : w ≠ 0 := Units.ne_zero _
  have key : W'.Δ * (w.den : ℤ) ^ 12 = w.num ^ 12 * 37 := by
    have h' : ((W'.Δ * (w.den : ℤ) ^ 12 : ℤ) : ℚ) = ((w.num ^ 12 * 37 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num, hw]
      ring
    exact_mod_cast h'
  have hcop : IsCoprime ((w.den : ℤ) ^ 12) (w.num ^ 12) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using w.reduced
  have hdvd : (w.den : ℤ) ^ 12 ∣ 37 := by
    have : (w.den : ℤ) ^ 12 ∣ 37 * w.num ^ 12 := ⟨W'.Δ, by linarith [key]⟩
    exact hcop.dvd_of_dvd_mul_right this
  have hle : (w.den : ℤ) ^ 12 ≤ 37 := Int.le_of_dvd (by norm_num) hdvd
  have hden : w.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ w.den := by have := w.den_pos; omega
    have : (2 : ℤ) ^ 12 ≤ (w.den : ℤ) ^ 12 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h2) 12
    norm_num at this
    linarith
  rw [hden] at key
  have hnum : w.num ≠ 0 := Rat.num_ne_zero.mpr hw0
  have h1 : (1 : ℤ) ≤ |w.num| ^ 12 := one_le_pow₀ (Int.one_le_abs hnum)
  rw [W37_Δ]
  have : W'.Δ = w.num ^ 12 * 37 := by simpa using key
  rw [this, abs_mul, abs_pow]
  norm_num
  linarith

/-- Hypotheses of `OverRationals` satisfiable for `37a1`. -/
theorem overRationals_hyps : W37.Δ ≠ 0 ∧ IsGloballyMinimal W37 :=
  ⟨W37_Δ_ne_zero, W37_isGloballyMinimal⟩

/-! ### `minDiscOrd`: the `sInf` set is nonempty exactly when `Δ ≠ 0` -/

section MinDisc

variable {F : Type} [Field F] [NumberField F]

theorem val_algebraMap_le_one (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    v.valuation F (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [valuation_of_algebraMap]; exact intValuation_le_one v r

/-- If `Δ = 0`, the set inside `minDiscOrd` is empty, so `minDiscOrd` is the junk value `0`.
`OverField` excludes this case by its hypothesis `W.Δ ≠ 0`. -/
theorem minDiscOrd_set_empty (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ = 0) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
  rintro W' ⟨⟨C, rfl⟩, -⟩
  rw [DivAt, WeierstrassCurve.variableChange_Δ, hΔ, mul_zero, map_zero]
  exact zero_le

/-- A model scaled by a common denominator `β` of the coefficients: integral at every place. -/
theorem exists_integral_model (W : WeierstrassCurve F) :
    ∃ C : WeierstrassCurve.VariableChange F, ∀ v : HeightOneSpectrum (𝓞 F), IntegralAt v (C • W) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 F))
    ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Finset F)
  set β : F := algebraMap (𝓞 F) F b with hβdef
  have hβ : β ≠ 0 := by
    rw [hβdef]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  have hint : ∀ a ∈ ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Finset F), ∃ r : 𝓞 F, algebraMap (𝓞 F) F r = β * a := by
    intro a ha
    obtain ⟨r, hr⟩ := hb a ha
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  refine ⟨⟨(Units.mk0 β hβ)⁻¹, 0, 0, 0⟩, fun v => ?_⟩
  have hβv : v.valuation F β ≤ 1 := val_algebraMap_le_one v b
  have key : ∀ a ∈ ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Finset F), ∀ k : ℕ,
      v.valuation F (β ^ (k + 1) * a) ≤ 1 := by
    intro a ha k
    obtain ⟨r, hr⟩ := hint a ha
    rw [pow_succ, mul_assoc, ← hr, map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hβv k) (val_algebraMap_le_one v r)
  simp only [IntegralAt, DivAt, CharP.cast_eq_zero, neg_zero, WithZero.exp_zero,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, inv_inv, Units.val_mk0]
  simp only [mul_zero, add_zero, sub_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using key W.a₁ (by simp) 0
  · exact key W.a₂ (by simp) 1
  · exact key W.a₃ (by simp) 2
  · exact key W.a₄ (by simp) 3
  · exact key W.a₆ (by simp) 5

theorem val_Δ_le_one_of_integral (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (h : IntegralAt v W) : v.valuation F W.Δ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  simp only [DivAt, CharP.cast_eq_zero, neg_zero, WithZero.exp_zero] at h1 h2 h3 h4 h6
  let O := (v.valuation F).integer
  let W'' : WeierstrassCurve O := ⟨⟨W.a₁, h1⟩, ⟨W.a₂, h2⟩, ⟨W.a₃, h3⟩, ⟨W.a₄, h4⟩, ⟨W.a₆, h6⟩⟩
  have hmap : W''.map O.subtype = W := by
    ext <;> rfl
  rw [← hmap, WeierstrassCurve.map_Δ]
  exact (W''.Δ).2

/-- **`sInf` not junk.** For `Δ ≠ 0`, at every place the set inside `minDiscOrd` is nonempty,
hence `minDiscOrd v W` is attained (it is a member of the set). -/
theorem minDiscOrd_set_nonempty (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
  obtain ⟨C, hC⟩ := exists_integral_model W
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have hv0 : v.valuation F (C • W).Δ ≠ 0 := by simpa using hΔ'
  set m : ℤ := WithZero.log (v.valuation F (C • W).Δ)
  have hm : WithZero.exp m = v.valuation F (C • W).Δ := WithZero.exp_log hv0
  refine ⟨(-m).toNat, C • W, ⟨⟨C, rfl⟩, hC v⟩, ?_⟩
  rw [DivAt, ← hm, WithZero.exp_le_exp]
  push_cast
  omega

theorem minDiscOrd_mem (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    minDiscOrd v W ∈ {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} :=
  Nat.sInf_mem (minDiscOrd_set_nonempty v W hΔ)

/-- **`finsum` not junk.** For `Δ ≠ 0`, `minDiscOrd v W = 0` for all but finitely many places,
so the `finsum` in `logMinDisc` is a genuine finite sum. -/
theorem minDiscOrd_support_finite (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | minDiscOrd v W ≠ 0}.Finite := by
  obtain ⟨C, hC⟩ := exists_integral_model W
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  refine (HeightOneSpectrum.Support.finite (𝓞 F) ((C • W).Δ)⁻¹).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  have hle := val_Δ_le_one_of_integral v _ (hC v)
  have hlt : v.valuation F (C • W).Δ < 1 := by
    refine lt_of_le_of_ne hle fun heq => hv ?_
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    refine ⟨C • W, ⟨⟨C, rfl⟩, hC v⟩, ?_⟩
    rw [DivAt, heq]
    simp
  have hv0 : v.valuation F (C • W).Δ ≠ 0 := by simpa using hΔ'
  exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv0, hlt⟩

theorem logMinDisc_support_finite (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).Finite := by
  refine (minDiscOrd_support_finite W hΔ).subset ?_
  intro v hv
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
  simpa using hv.1

theorem condExp_support_finite (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).Finite := by
  refine (minDiscOrd_support_finite W hΔ).subset ?_
  intro v hv
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
  simp only [Set.mem_ofPred_eq]
  intro h0
  apply hv.1
  simp [condExp, h0]

end MinDisc

/-- Hypotheses of `OverField` satisfiable: `F = ℚ`, `d = 1`, `W = 37a1`. -/
theorem overField_hyps : Module.finrank ℚ ℚ = 1 ∧ (W37.baseChange ℚ).Δ ≠ 0 := by
  refine ⟨Module.finrank_self ℚ, ?_⟩
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, W37_Δ]
  norm_num

/-! ### `oggValues` is nonempty for concrete curves over `ℚ_11` (`f = 1`) -/

section Ogg

instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem valuation_neg_one : (-1 : ℤ_[11]).valuation = 0 := by
  have := PadicInt.valuation_mul (p := 11) (x := -1) (y := -1) (by norm_num) (by norm_num)
  rw [neg_one_mul, neg_neg, PadicInt.valuation_one] at this
  omega

/-- Generic criterion: an integral Weierstrass equation with `Δ = -11ⁿ` (`n ≥ 1`) and `11 ∤ c₄`
is in Tate form of Kodaira type `Iₙ` at `11`, so `1 ∈ oggValues` (`f + n = v(Δ) + 1`). -/
theorem one_mem_oggValues_of (W : WeierstrassCurve ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hΔ : W.Δ = -(11 : ℤ) ^ n) (hc : ¬ (11 : ℤ) ∣ W.c₄) :
    1 ∈ oggValues ((W.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11]) := by
  set W' := W.map (Int.castRingHom ℤ_[11]) with hW'
  have hΔ' : W'.Δ = ((-(11 : ℤ) ^ n : ℤ) : ℤ_[11]) := by
    rw [hW', WeierstrassCurve.map_Δ, hΔ]; exact eq_intCast _ _
  have hc' : W'.c₄ = ((W.c₄ : ℤ) : ℤ_[11]) := by
    rw [hW', WeierstrassCurve.map_c₄]; exact eq_intCast _ _
  have htate : IsTateForm W' (.typeI n) := by
    refine ⟨?_, ?_, Or.inr ?_⟩
    · rw [hΔ']; exact (PadicInt.pow_p_dvd_int_iff n _).mpr (by push_cast; exact (dvd_neg).mpr dvd_rfl)
    · rw [hΔ']
      intro h
      have h1 := (dvd_neg).mp ((PadicInt.pow_p_dvd_int_iff (n + 1) _).mp h)
      push_cast at h1
      have h2 := Int.le_of_dvd (by positivity) h1
      have h3 : (11 : ℤ) ^ n < 11 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    · rw [hc']
      intro h
      have h' : ((11 : ℕ) : ℤ_[11]) ^ 1 ∣ ((W.c₄ : ℤ) : ℤ_[11]) := by rwa [pow_one]
      exact hc (by simpa using (PadicInt.pow_p_dvd_int_iff 1 W.c₄).mp h')
  have hval : W'.Δ.valuation = n := by
    have h : W'.Δ = ((11 : ℕ) : ℤ_[11]) ^ n * (-1) := by rw [hΔ']; push_cast; ring
    rw [h, PadicInt.valuation_p_pow_mul n (-1) (by norm_num), valuation_neg_one, add_zero]
  refine ⟨W', .typeI n, ⟨1, one_smul _ _⟩, htate, ?_⟩
  rw [hval]
  show 1 + max n 1 = n + 1
  rw [max_eq_left hn, add_comm]

/-- `y² + y = x³ - x²` (Cremona `11a3`): `Δ = -11`, type `I₁`. -/
def W11a3 : WeierstrassCurve ℤ := ⟨0, -1, 1, 0, 0⟩

theorem W11a3_Δ : W11a3.Δ = -11 := by decide

theorem W11a3_c₄ : W11a3.c₄ = 16 := by decide

/-- `y² + y = x³ - x² - 10x - 20` (Cremona `11a1`): `Δ = -11⁵`, type `I₅`. -/
def W11a1 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem W11a1_Δ : W11a1.Δ = -161051 := by decide

theorem W11a1_c₄ : W11a1.c₄ = 496 := by decide

/-- **`oggValues` not junk** (requested curve `y² + y = x³ - x²` over `ℚ_11`): `1 ∈ oggValues`. -/
theorem one_mem_oggValues_11a3 :
    1 ∈ oggValues ((W11a3.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11]) :=
  one_mem_oggValues_of W11a3 1 le_rfl (by rw [W11a3_Δ]; norm_num) (by rw [W11a3_c₄]; norm_num)

/-- Same for `11a1` over `ℚ_11` (type `I₅`, five components, `v(Δ) = 5`). -/
theorem one_mem_oggValues_11a1 :
    1 ∈ oggValues ((W11a1.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11]) :=
  one_mem_oggValues_of W11a1 5 (by norm_num) (by rw [W11a1_Δ]; norm_num) (by rw [W11a1_c₄]; norm_num)

theorem oggValues_nonempty_11a3 :
    (oggValues ((W11a3.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11])).Nonempty :=
  ⟨1, one_mem_oggValues_11a3⟩

theorem conductorExponent_le_one_11a3 :
    conductorExponent ((W11a3.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11]) ≤ 1 :=
  Nat.sInf_le one_mem_oggValues_11a3

theorem conductorExponent_le_one_11a1 :
    conductorExponent ((W11a1.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11]) ≤ 1 :=
  Nat.sInf_le one_mem_oggValues_11a1

/-- These `ℚ_11`-curves are base changes of the rational curves, i.e. exactly the curves whose
exponent enters `conductor (W.baseChange ℚ)`. -/
theorem baseChange_eq (W : WeierstrassCurve ℤ) :
    (W.map (Int.castRingHom ℤ_[11])).baseChange ℚ_[11] = (W.baseChange ℚ).baseChange ℚ_[11] := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  try exact RingHom.ext_int _ _

end Ogg

end SzpiroConjectureNV

#print axioms SzpiroConjectureNV.overRationals_unfold
#print axioms SzpiroConjectureNV.sizeRoot_exponent_pos
#print axioms SzpiroConjectureNV.W37_Δ
#print axioms SzpiroConjectureNV.W37_c₄
#print axioms SzpiroConjectureNV.W37_isGloballyMinimal
#print axioms SzpiroConjectureNV.overRationals_hyps
#print axioms SzpiroConjectureNV.minDiscOrd_set_empty
#print axioms SzpiroConjectureNV.exists_integral_model
#print axioms SzpiroConjectureNV.val_Δ_le_one_of_integral
#print axioms SzpiroConjectureNV.minDiscOrd_set_nonempty
#print axioms SzpiroConjectureNV.minDiscOrd_mem
#print axioms SzpiroConjectureNV.minDiscOrd_support_finite
#print axioms SzpiroConjectureNV.logMinDisc_support_finite
#print axioms SzpiroConjectureNV.condExp_support_finite
#print axioms SzpiroConjectureNV.overField_hyps
#print axioms SzpiroConjectureNV.valuation_neg_one
#print axioms SzpiroConjectureNV.one_mem_oggValues_of
#print axioms SzpiroConjectureNV.W11a3_Δ
#print axioms SzpiroConjectureNV.W11a3_c₄
#print axioms SzpiroConjectureNV.W11a1_Δ
#print axioms SzpiroConjectureNV.W11a1_c₄
#print axioms SzpiroConjectureNV.one_mem_oggValues_11a3
#print axioms SzpiroConjectureNV.one_mem_oggValues_11a1
#print axioms SzpiroConjectureNV.oggValues_nonempty_11a3
#print axioms SzpiroConjectureNV.conductorExponent_le_one_11a3
#print axioms SzpiroConjectureNV.conductorExponent_le_one_11a1
#print axioms SzpiroConjectureNV.baseChange_eq
