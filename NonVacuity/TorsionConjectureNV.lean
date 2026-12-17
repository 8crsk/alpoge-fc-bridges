import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `TorsionConjecture`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `TorsionConjectureNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TorsionConjecture

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end AbelianVariety

end AbelianSetting

noncomputable section

namespace TorsionPoints

open Module Matrix

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

end TorsionPoints

end

noncomputable section

namespace TorsionPoints

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev GeometricPoint : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def arithmeticAction (s : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def TorsionCM : Prop :=
  {P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints

end

open AbelianSetting Module in
def Torsion : Prop := ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  TorsionPoints.TorsionCM (TorsionPoints.bound g d) A

def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties

end TorsionConjecture

-- ===================== sanity suite =====================

namespace TorsionConjectureNV

open TorsionConjecture TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints
open Polynomial NumberField ComplexConjugate

/-! ### `IsCM` holds on the expected elements -/

/-- Rationals satisfy `IsCM` (witness `y = x`). -/
theorem isCM_rat (q : ℚ) : IsCM (algebraMap ℚ Algebraic q) := by
  refine ⟨algebraMap ℚ Algebraic q, fun e => ?_⟩
  have h : e (algebraMap ℚ Algebraic q) = (q : ℂ) := eq_ratCast (e.comp (algebraMap ℚ Algebraic)) q
  rw [h, map_ratCast]

theorem im_eq_zero_of_sq_eq_two {z : ℂ} (h : z ^ 2 = 2) : z.im = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  norm_num at h1 h2
  rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h | h
  · rw [h] at h1; nlinarith [mul_self_nonneg z.im]
  · exact h

theorem re_eq_zero_of_sq_eq_neg_one {z : ℂ} (h : z ^ 2 = -1) : z.re = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  norm_num at h1 h2
  rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h | h
  · exact h
  · rw [h] at h1; nlinarith [mul_self_nonneg z.re]

/-- `√2` (a totally real element) satisfies `IsCM` (witness `y = x`). -/
theorem isCM_of_sq_eq_two (x : Algebraic) (hx : x ^ 2 = 2) : IsCM x := by
  refine ⟨x, fun e => ?_⟩
  have h : (e x) ^ 2 = 2 := by rw [← map_pow, hx, map_ofNat]
  exact (RCLike.conj_eq_iff_im.mpr (im_eq_zero_of_sq_eq_two h)).symm

/-- `i` (a CM element) satisfies `IsCM` (witness `y = -x`). -/
theorem isCM_of_sq_eq_neg_one (x : Algebraic) (hx : x ^ 2 = -1) : IsCM x := by
  refine ⟨-x, fun e => ?_⟩
  have h : (e x) ^ 2 = -1 := by rw [← map_pow, hx, map_neg, map_one]
  have hre := re_eq_zero_of_sq_eq_neg_one h
  rw [map_neg]
  apply Complex.ext <;> simp [hre]

theorem exists_sqrt_two : ∃ x : Algebraic, x ^ 2 = 2 := IsAlgClosed.exists_pow_nat_eq 2 (by norm_num)

theorem exists_sqrt_neg_one : ∃ x : Algebraic, x ^ 2 = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)

/-- Roots of unity satisfy `IsCM` (witness `y = ζ⁻¹`). -/
theorem isCM_of_isOfFinOrder (ζ : Algebraic) (hζ : IsOfFinOrder ζ) : IsCM ζ := by
  obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  refine ⟨ζ⁻¹, fun e => ?_⟩
  have h1 : (e ζ) ^ n = 1 := by rw [← map_pow, hζn, map_one]
  have hnorm : ‖e ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
  have hmul : e ζ * conj (e ζ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  rw [map_inv₀]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Every element of a totally real number field (inside `Q̄`) satisfies `IsCM`. -/
theorem isCM_of_mem_totallyReal (F : Ground) [NumberField F] (hF : IsTotallyReal F) (x : Algebraic)
    (hx : x ∈ F) : IsCM x := by
  refine ⟨x, fun e => ?_⟩
  have hφ := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F Algebraic))
  have h := congrArg (fun φ : F →+* ℂ => φ ⟨x, hx⟩) (ComplexEmbedding.isReal_iff.mp hφ)
  simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at h
  exact h.symm

/-- Every element of a CM number field (inside `Q̄`) satisfies `IsCM` (witness: its complex
conjugate `complexConj F x`). -/
theorem isCM_of_mem_cmField (F : Ground) [NumberField F] (hF : IsCMField F) (x : Algebraic)
    (hx : x ∈ F) : IsCM x :=
  ⟨(IsCMField.complexConj F ⟨x, hx⟩ : F), fun e =>
    IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩⟩

/-- **The `CMFieldProperties` conjunct of the statement is provable outright.** It is a sanity
specification of `IsCM` (roots of unity, totally real fields and CM fields lie in the field
cut out by `IsCM`), not part of the deep content. -/
theorem cmFieldProperties : CMFieldProperties := by
  refine ⟨isCM_of_isOfFinOrder, fun F _ hF x hx => ?_⟩
  rcases hF with hF | hF
  · exact isCM_of_mem_totallyReal F hF x hx
  · exact isCM_of_mem_cmField F hF x hx

/-! ### `IsCM` fails for `∛2` -/

theorem two_not_cube (b : ℚ) : b ^ 3 ≠ 2 := by
  intro hb
  have hr : ((b : ℝ)) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast hb
  have hirr : Irrational (b : ℝ) := by
    refine irrational_nrt_of_notint_nrt 3 2 hr ?_ (by norm_num)
    rintro ⟨y, hy⟩
    rw [hy] at hr
    have hy3 : y ^ 3 = 2 := by exact_mod_cast hr
    rw [show y ^ 3 = y * y * y by ring] at hy3
    rcases (show y ≤ 0 ∨ y = 1 ∨ 2 ≤ y by omega) with h | h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg y) h
      linarith
    · subst h; norm_num at hy3
    · have h4 : 2 * 2 ≤ y * y := Int.mul_le_mul h h (by norm_num) (by omega)
      have h8 : 2 * 2 * 2 ≤ y * y * y := Int.mul_le_mul h4 h (by norm_num) (by omega)
      linarith
  exact (Rat.not_irrational b) hirr

theorem minpoly_cbrt (x : Algebraic) (hx : x ^ 3 = 2) : minpoly ℚ x = X ^ 3 - C 2 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact X_pow_sub_C_irreducible_of_prime Nat.prime_three two_not_cube
  · simp [hx]
  · exact monic_X_pow_sub_C 2 (by norm_num)

/-- Embedding extension: every complex root of the minimal polynomial of `x` is `e x` for some
embedding `e : Q̄ →+* ℂ`. -/
theorem exists_embedding (x : Algebraic) (a : ℂ) (ha : aeval a (minpoly ℚ x) = 0) :
    ∃ e : Algebraic →+* ℂ, e x = a := by
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y => ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩) ha
  exact ⟨φ.toRingHom, hφ⟩

/-- The real cube root of `2`. -/
noncomputable def cbrt2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

theorem cbrt2_pos : 0 < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _

theorem cbrt2_cube : cbrt2 ^ 3 = 2 := by
  rw [cbrt2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω_cube : ω ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h4 : Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3 = 3 * Real.sqrt 3 := by rw [h3]
  apply Complex.ext
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    linarith
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    linarith

/-- **`∛2` does not satisfy `IsCM`**: the non-normal cubic field `ℚ(∛2)` is not fixed by a
complex conjugation that commutes with every embedding. -/
theorem not_isCM_of_cube_eq_two (x : Algebraic) (hx : x ^ 3 = 2) : ¬ IsCM x := by
  rintro ⟨y, hy⟩
  have hmin := minpoly_cbrt x hx
  have hrC : ((cbrt2 : ℂ)) ^ 3 = 2 := by rw [← Complex.ofReal_pow, cbrt2_cube]; norm_num
  obtain ⟨e₁, he₁⟩ := exists_embedding x (cbrt2 : ℂ) (by rw [hmin]; simp [hrC])
  obtain ⟨e₂, he₂⟩ := exists_embedding x (ω * cbrt2) (by rw [hmin]; simp [mul_pow, ω_cube, hrC])
  have h1 : e₁ y = e₁ x := by rw [hy e₁, he₁, Complex.conj_ofReal]
  have hyx : y = x := e₁.injective h1
  have h2 := hy e₂
  rw [hyx, he₂] at h2
  have h3 := congrArg Complex.im h2
  simp only [ω, Complex.mul_im, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h3
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [mul_pos hs cbrt2_pos]

theorem exists_cube_root_two : ∃ x : Algebraic, x ^ 3 = 2 := IsAlgClosed.exists_pow_nat_eq 2 (by norm_num)

/-! ### `{x | IsCM x}` is a proper subfield of `Q̄`, strictly larger than `ℚ` -/

/-- `IsCM` cuts out a subfield. -/
def cmSubfield : Subfield Algebraic where
  carrier := {x | IsCM x}
  zero_mem' := ⟨0, fun e => by simp⟩
  one_mem' := ⟨1, fun e => by simp⟩
  add_mem' := by
    rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya + yb, fun e => by rw [map_add, map_add, map_add, ha e, hb e]⟩
  mul_mem' := by
    rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya * yb, fun e => by rw [map_mul, map_mul, map_mul, ha e, hb e]⟩
  neg_mem' := by
    rintro a ⟨ya, ha⟩
    exact ⟨-ya, fun e => by rw [map_neg, map_neg, map_neg, ha e]⟩
  inv_mem' := by
    rintro a ⟨ya, ha⟩
    exact ⟨ya⁻¹, fun e => by rw [map_inv₀, map_inv₀, map_inv₀, ha e]⟩

theorem mem_cmSubfield (x : Algebraic) : x ∈ cmSubfield ↔ IsCM x := Iff.rfl

/-- The `IsCM` subfield is proper: it omits every cube root of `2`. -/
theorem cmSubfield_ne_top : cmSubfield ≠ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := exists_cube_root_two
  have : x ∈ cmSubfield := h ▸ Subfield.mem_top x
  exact not_isCM_of_cube_eq_two x hx this

/-- The `IsCM` subfield is not `ℚ`: it contains `i`, which is not rational. -/
theorem cmSubfield_contains_irrational :
    ∃ x ∈ cmSubfield, x ∉ Set.range (algebraMap ℚ Algebraic) := by
  obtain ⟨x, hx⟩ := exists_sqrt_neg_one
  refine ⟨x, isCM_of_sq_eq_neg_one x hx, ?_⟩
  rintro ⟨q, rfl⟩
  have : algebraMap ℚ Algebraic (q ^ 2) = algebraMap ℚ Algebraic (-1) := by
    rw [map_pow, hx, map_neg, map_one]
  have hq := (algebraMap ℚ Algebraic).injective this
  nlinarith [sq_nonneg q]

/-! ### The explicit bound -/

theorem bound_pos (g d : ℕ) (hd : 1 ≤ d) : 1 ≤ bound g d := by
  unfold bound
  apply Nat.one_le_pow
  exact Nat.mul_pos (ack_pos _ _) hd

end TorsionConjectureNV

#print axioms TorsionConjectureNV.isCM_rat
#print axioms TorsionConjectureNV.isCM_of_sq_eq_two
#print axioms TorsionConjectureNV.isCM_of_sq_eq_neg_one
#print axioms TorsionConjectureNV.exists_sqrt_two
#print axioms TorsionConjectureNV.exists_sqrt_neg_one
#print axioms TorsionConjectureNV.isCM_of_isOfFinOrder
#print axioms TorsionConjectureNV.isCM_of_mem_totallyReal
#print axioms TorsionConjectureNV.isCM_of_mem_cmField
#print axioms TorsionConjectureNV.cmFieldProperties
#print axioms TorsionConjectureNV.two_not_cube
#print axioms TorsionConjectureNV.minpoly_cbrt
#print axioms TorsionConjectureNV.exists_embedding
#print axioms TorsionConjectureNV.ω_cube
#print axioms TorsionConjectureNV.not_isCM_of_cube_eq_two
#print axioms TorsionConjectureNV.exists_cube_root_two
#print axioms TorsionConjectureNV.mem_cmSubfield
#print axioms TorsionConjectureNV.cmSubfield_ne_top
#print axioms TorsionConjectureNV.cmSubfield_contains_irrational
#print axioms TorsionConjectureNV.bound_pos
