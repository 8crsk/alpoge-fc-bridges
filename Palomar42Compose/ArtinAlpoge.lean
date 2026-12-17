import Mathlib
import FormalConjecturesProofs.ArtinPrimitiveRootsERHFC

/-!
# Composition: Alpöge's ERH ⇒ Hooley's hypothesis ⇒ Artin's primitive root conjecture

Built on the toolchain of Palomar entry PALOMAR-2026-12-09-000042
(`ChironTheCentaur/formal-conjectures-proofs` @ `4f4dc23a`, Lean v4.35.0, Mathlib `56a00585`).
The four theorems `ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.*` are imported
from that entry (S. Niedzielski), unchanged.

1. `FC.ArtinPrimitiveRootsConjecture.*_statement` are the four `research open` statements of
   Formal Conjectures @ `dafc97c4`, `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`
   (`artin_primitive_roots.parts.i`, `.parts.ii`, and the two odd-power variants), verbatim, over
   the entry's root-namespace copies of `Set.HasDensity`, `Nat.squarefreePart`, `ERH.*` and
   `ArtinPrimitiveRootsConjecture.*`.
2. Section `Fidelity` re-copies those definitions from FC @ `dafc97c4` under `FC.Copy.` names
   (verbatim except that dot notation `S.partialDensity`, `b.squarefreePart` is spelled out)
   and checks by `rfl` that the entry's constants are definitionally equal to them.
3. `ExtendedRiemannHypothesis.Statement` is copied verbatim from Alpöge's
   `statements_only/ExtendedRiemannHypothesis.lean`; `ERHBridge.*` is copied verbatim from
   A. Sutherland's `ERHBridge.lean`; `hooleyHypothesis_of_alpoge` is `HooleyBridge.lean`.
-/

/-! ## 1. Formal Conjectures statements (unconditional Artin) -/

namespace FC

open ArtinPrimitiveRootsConjecture

namespace ArtinPrimitiveRootsConjecture

/-- FC `artin_primitive_roots.parts.i`. -/
def artin_primitive_roots.parts.i_statement : Prop :=
  ∀ a : ℤ, ¬IsSquare a → a ≠ -1 →
    ∃ x > 0, (S a).HasDensity x {p | p.Prime}

/-- FC `artin_primitive_roots.parts.ii`. -/
def artin_primitive_roots.parts.ii_statement : Prop :=
  ∀ a a_0 b : ℤ, a = a_0 * b ^ 2 →
    (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
    ¬a_0 ≡ 1 [ZMOD 4] →
    (S a).HasDensity ArtinConstant {p | p.Prime}

/-- FC `artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
def artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one_statement : Prop :=
  ∀ a m b : ℕ, a = b ^ m → (∀ u v, 1 < u → b ≠ v^u) → 1 < m →
    Odd m → ¬ b.squarefreePart ≡ 1 [MOD 4] →
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

/-- FC `artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
def artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one_statement : Prop :=
  ∀ a m b : ℕ, a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m →
    Odd m → b.squarefreePart ≡ 1 [MOD 4] →
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime}

end ArtinPrimitiveRootsConjecture

end FC

/-! ## 2. Fidelity: the entry's definitions are FC @ `dafc97c4` -/

section Fidelity

open Filter Set
open scoped Topology

namespace FC.Copy

noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

open Polynomial in
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p-1 : ℕ)}

noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, p * (p - 2 : ℝ) / (p ^ 2 - p - 1)

noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  (1 - (∏ p ∈ ((squarefreePart b).gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ (squarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)))

end FC.Copy

open ArtinPrimitiveRootsConjecture in
/-- The arrow-form `_statement` defs are the FC theorem types with FC's binders, verbatim. -/
example : FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i_statement ↔
    ∀ (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1),
      ∃ x > 0, (S a).HasDensity x {p | p.Prime} := Iff.rfl

open ArtinPrimitiveRootsConjecture in
example : FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii_statement ↔
    ∀ (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
      (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
      (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]),
      (S a).HasDensity ArtinConstant {p | p.Prime} := Iff.rfl

open ArtinPrimitiveRootsConjecture in
example : FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one_statement ↔
    ∀ (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v^u) (hm₁ : 1 < m)
      (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4]),
      (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} := Iff.rfl

open ArtinPrimitiveRootsConjecture in
example : FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one_statement ↔
    ∀ (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
      (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4]),
      (S a).HasDensity
        (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
        {p | p.Prime} := Iff.rfl

example : @Set.partialDensity = @FC.Copy.partialDensity := rfl
example : @Set.HasDensity = @FC.Copy.HasDensity := rfl
example : Nat.squarefreePart = FC.Copy.squarefreePart := rfl
example : @ERH.IsDedekindZeta = @FC.Copy.IsDedekindZeta := rfl
example : @ERH.ExtendedRiemannHypothesis = @FC.Copy.ExtendedRiemannHypothesis := rfl
example : ArtinPrimitiveRootsConjecture.HooleyHypothesis = FC.Copy.HooleyHypothesis := rfl
example : ArtinPrimitiveRootsConjecture.S = FC.Copy.S := rfl
example : ArtinPrimitiveRootsConjecture.ArtinConstant = FC.Copy.ArtinConstant := rfl
example : ArtinPrimitiveRootsConjecture.powCorrectionFactor = FC.Copy.powCorrectionFactor := rfl
example : ArtinPrimitiveRootsConjecture.entanglementFactor = FC.Copy.entanglementFactor := rfl

end Fidelity

/-! ## 3. Alpöge -/

section AlpogeCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis

end AlpogeCopy

/-! ## Sutherland's bridge (verbatim, with `FC.ERH` read as the entry's `ERH`) -/

namespace ERHBridge

/-- Identity theorem on `ℂ ∖ {1}`: two functions holomorphic on `{1}ᶜ` which agree with a common
function `g` on the half-plane `1 < re s` agree on all of `{1}ᶜ`. -/
theorem eqOn_compl_one (g Z W : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z {1}ᶜ) (hZg : ∀ s : ℂ, 1 < s.re → Z s = g s)
    (hW : DifferentiableOn ℂ W {1}ᶜ) (hWg : ∀ s : ℂ, 1 < s.re → W s = g s) :
    Set.EqOn Z W {1}ᶜ := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine (hZ.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hW.analyticOnNhd hopen) hpre h2 ?_
  filter_upwards [hU] with s hs
  rw [hZg s hs, hWg s hs]

/-- **B.** Alpöge's statement implies the Formal Conjectures statement, for `K : Type`. -/
theorem fc_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (K : Type) [Field K] [NumberField K] : ERH.ExtendedRiemannHypothesis K := by
  obtain ⟨Z₀, hZ₀, hZ₀eq, hzero⟩ := h K
  rintro Z ⟨hZ, hZeq⟩ s hs0 hs1 hZs
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at hs1
  have hW : DifferentiableOn ℂ (fun s : ℂ ↦ Z₀ s / (s - 1)) {1}ᶜ := by
    intro t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    exact ((hZ₀ t).div ((differentiableAt_id).sub_const 1) ht').differentiableWithinAt
  have hWeq : ∀ t : ℂ, 1 < t.re →
      (fun s : ℂ ↦ Z₀ s / (s - 1)) t = NumberField.dedekindZeta K t := by
    intro t ht
    have ht' : t - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at ht
      simp at ht
    simp only [hZ₀eq t ht]
    field_simp
  have key := eqOn_compl_one (NumberField.dedekindZeta K) Z _ hZ hZeq hW hWeq hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  refine hzero s hs0 ?_
  have : Z₀ s / (s - 1) = 0 := by rw [← hZs]; exact key.symm
  simpa [hs'] using this

end ERHBridge

/-! ## Composition -/

namespace ArtinAlpoge

open Polynomial
open ArtinPrimitiveRootsConjecture

/-- Alpöge's ERH implies FC's `HooleyHypothesis a` for every integer `a` (`HooleyBridge.lean`). -/
theorem hooleyHypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement) (a : ℤ) :
    HooleyHypothesis a := by
  intro k _
  let _ := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
  exact ERHBridge.fc_of_alpoge h _

theorem fc_artin_primitive_roots_parts_i_of_alpoge (h : ExtendedRiemannHypothesis.Statement) :
    FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i_statement :=
  fun a ha ha' =>
    conditional_artin_primitive_roots.parts.i a ha ha' (hooleyHypothesis_of_alpoge h a)

theorem fc_artin_primitive_roots_parts_ii_of_alpoge (h : ExtendedRiemannHypothesis.Statement) :
    FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii_statement :=
  fun a a_0 b ha ha' ha_0 ha_0' =>
    conditional_artin_primitive_roots.parts.ii a a_0 b ha ha' ha_0 ha_0'
      (hooleyHypothesis_of_alpoge h a)

theorem fc_artin_primitive_roots_pow_not_modeq_one_of_alpoge
    (h : ExtendedRiemannHypothesis.Statement) :
    FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one_statement :=
  fun a m b ha hb hm₁ hm₂ hb' =>
    conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
      a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis_of_alpoge h a)

theorem fc_artin_primitive_roots_pow_modeq_one_of_alpoge
    (h : ExtendedRiemannHypothesis.Statement) :
    FC.ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one_statement :=
  fun a m b ha hb hm₁ hm₂ hb' =>
    conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
      a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis_of_alpoge h a)

end ArtinAlpoge

#print axioms ERHBridge.eqOn_compl_one
#print axioms ERHBridge.fc_of_alpoge
#print axioms ArtinAlpoge.hooleyHypothesis_of_alpoge
#print axioms ArtinAlpoge.fc_artin_primitive_roots_parts_i_of_alpoge
#print axioms ArtinAlpoge.fc_artin_primitive_roots_parts_ii_of_alpoge
#print axioms ArtinAlpoge.fc_artin_primitive_roots_pow_not_modeq_one_of_alpoge
#print axioms ArtinAlpoge.fc_artin_primitive_roots_pow_modeq_one_of_alpoge
