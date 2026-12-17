import Mathlib

/-!
# Bridge: Alpöge's Extended Riemann Hypothesis implies Hooley's hypothesis

The definitions below are verbatim copies (attributes and `module`/`public`/`@[expose]` lines
stripped) of the statements in

1. Formal Conjectures @ `dafc97c4`, `FormalConjectures/Millennium/RiemannHypothesis.lean`
   (namespace `ERH`, here `FC.ERH`);
2. Formal Conjectures @ `dafc97c4`, `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`
   (namespace `ArtinPrimitiveRootsConjecture`, here `FC.ArtinPrimitiveRootsConjecture`); only
   `HooleyHypothesis` is needed;
3. Alpöge's `statements_only/ExtendedRiemannHypothesis.lean`.

The identity-theorem lemma `ERHBridge.eqOn_compl_one` and the bridge `ERHBridge.fc_of_alpoge` are
copied verbatim from A. Sutherland's `ERHBridge.lean`
(https://math.mit.edu/~drew/alpoge-anon-claude/). The only new step is
`HooleyBridge.fc_hooleyHypothesis_of_alpoge`: the Kummer field `(X ^ k - C (a : ℚ)).SplittingField`
lives in `Type`, so Sutherland's bridge applies to it with the instance
`NumberField.of_module_finite` used by FC.
-/

/-! ## 1. Formal Conjectures: ERH -/

namespace FC

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

/-! ## 2. Formal Conjectures: Hooley's hypothesis -/

open ERH
open scoped Topology Nat

namespace ArtinPrimitiveRootsConjecture

open Polynomial in
/-- **Hooley's hypothesis** for $a$: the Riemann hypothesis holds for the Dedekind zeta function
of the Kummer field $\mathbb{Q}(\zeta_k, a^{1/k})$, the splitting field of $X^k - a$ over
$\mathbb{Q}$, for every squarefree $k$. This is the hypothesis under which Hooley [Ho67] proved
Artin's conjecture. It is a special case of `ERH.extended_riemann_hypothesis`. -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

end ArtinPrimitiveRootsConjecture

end FC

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

/-! ## Sutherland's bridge (verbatim) -/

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
    (K : Type) [Field K] [NumberField K] : FC.ERH.ExtendedRiemannHypothesis K := by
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

/-! ## Bridge theorem -/

namespace HooleyBridge

open Polynomial

/-- Alpöge's ERH implies FC's `HooleyHypothesis a` for every integer `a`. -/
theorem fc_hooleyHypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement) (a : ℤ) :
    FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a := by
  intro k _
  let _ := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
  exact ERHBridge.fc_of_alpoge h _

end HooleyBridge

#print axioms ERHBridge.eqOn_compl_one
#print axioms ERHBridge.fc_of_alpoge
#print axioms HooleyBridge.fc_hooleyHypothesis_of_alpoge
