import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `UniformMordellCount`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `UniformMordellCountNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformMordellCount

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.CurveBounds
open Arithmetic.VojtaInequality.EffectiveForm Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end Arithmetic.CurveBounds

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve
end Arithmetic

end

def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound

end UniformMordellCount

-- ===================== sanity suite =====================

namespace UniformMordellCountNV

open UniformMordellCount UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm
open UniformMordellCount.Arithmetic.CurveBounds UniformMordellCount.Arithmetic

theorem jump_unfold (G : ℕ → ℕ) (b : ℕ) : jump G b = G^[G^[99] b] b := rfl

theorem iterate_ge (G : ℕ → ℕ) (hG : ∀ b, b < G b) (n b : ℕ) : b + n ≤ G^[n] b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (G b); have := hG b; omega

theorem iterate_mono (G : ℕ → ℕ) (hG : ∀ b, b < G b) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  have := iterate_ge G hG k (G^[m] b); omega

theorem le_jump (G : ℕ → ℕ) (hG : ∀ b, b < G b) (b : ℕ) : G b ≤ jump G b := by
  have h1 : 1 ≤ G^[99] b := by have := iterate_ge G hG 99 b; omega
  exact iterate_mono G hG h1 b

theorem lt_jump (G : ℕ → ℕ) (hG : ∀ b, b < G b) (b : ℕ) : b < jump G b :=
  lt_of_lt_of_le (hG b) (le_jump G hG b)

/-- The explicit bound is at least the Ackermann seed `ack (4b+21) (b+5)` (in particular `> b`),
so the uniform bound is not junk-small. -/
theorem ack_le_degreeBound (b : ℕ) : ack (4 * b + 21) (b + 5) ≤ degreeBound b := by
  unfold degreeBound
  suffices h : ∀ k, (∀ c, c < (jump^[k] fun b => ack (4 * b + 21) (b + 5)) c) ∧
      ∀ c, ack (4 * c + 21) (c + 5) ≤ (jump^[k] fun b => ack (4 * b + 21) (b + 5)) c from (h 16).2 b
  intro k
  induction k with
  | zero => exact ⟨fun c => (by omega : c < c + 5).trans (lt_ack_right _ _), fun c => le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun c => lt_jump _ ih.1 c, fun c => (ih.2 c).trans (le_jump _ ih.1 c)⟩

theorem lt_degreeBound (b : ℕ) : b < degreeBound b :=
  (by omega : b < b + 5).trans ((lt_ack_right _ _).trans_le (ack_le_degreeBound b))

/-- `UniformPoints` is monotone in the bound. -/
theorem uniformPoints_mono {G G' : ℕ → ℕ} (hG : ∀ n, G n ≤ G' n) (h : SmoothCurve.UniformPoints G) :
    SmoothCurve.UniformPoints G' := fun F _ _ C hC =>
  (h F C hC).trans (by exact_mod_cast hG _)

/-- `ENat.card` is `⊤` on infinite point sets, so `UniformPoints` genuinely asserts finiteness. -/
theorem card_point_lt_top_of_uniformPoints {G : ℕ → ℕ} (h : SmoothCurve.UniformPoints G)
    (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (hC : 2 ≤ C.genus) :
    Finite C.Point := by
  have := h F C hC
  rw [← ENat.card_lt_top]
  exact lt_of_le_of_lt this (ENat.coe_lt_top _)

end UniformMordellCountNV

#print axioms UniformMordellCountNV.jump_unfold
#print axioms UniformMordellCountNV.iterate_ge
#print axioms UniformMordellCountNV.iterate_mono
#print axioms UniformMordellCountNV.le_jump
#print axioms UniformMordellCountNV.lt_jump
#print axioms UniformMordellCountNV.ack_le_degreeBound
#print axioms UniformMordellCountNV.lt_degreeBound
#print axioms UniformMordellCountNV.uniformPoints_mono
#print axioms UniformMordellCountNV.card_point_lt_top_of_uniformPoints
