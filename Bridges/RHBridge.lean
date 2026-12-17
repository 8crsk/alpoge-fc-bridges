import Mathlib

/-!
# Bridge: Alpöge's Extended Riemann Hypothesis implies the Riemann Hypothesis

The definitions below are verbatim copies of the statements in

1. Formal Conjectures @ `dafc97c4`, `FormalConjectures/Millennium/RiemannHypothesis.lean`
   (namespace `RiemannHypothesis`, here `FC.RiemannHypothesis`): the sorry'd theorem
   `riemannHypothesis : RiemannHypothesis` is Mathlib's `RiemannHypothesis`;
2. Formal Conjectures @ `dafc97c4`, `FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean`
   (`Complex.zeroCountOn`) and `FormalConjectures/Wikipedia/DensityHypothesis.lean`
   (`DensityHypothesis.zetaZeroCount`, `density_hypothesis_zeta_zeros`), here under `FC.`;
3. Alpöge's `statements_only/ExtendedRiemannHypothesis.lean`.

The identity-theorem lemma `ERHBridge.eqOn_compl_one` is copied verbatim from A. Sutherland's
`ERHBridge.lean` (https://math.mit.edu/~drew/alpoge-anon-claude/).

Proof outline. Alpöge's statement for `F = ℚ` gives an entire `Z` with
`Z s = (s - 1) * dedekindZeta ℚ s` on `re s > 1` and with no zeros off the critical line in
`re s > 0`. We show `dedekindZeta ℚ = riemannZeta` on `re s > 1` (each `n` is the norm of
exactly one ideal of `𝓞 ℚ ≃ ℤ`), so `Z s = (s - 1) * riemannZeta s` on `ℂ ∖ {1}` by the identity
theorem. Zeros with `re s > 0` are handled by Alpöge's statement; zeros with `re s ≤ 0` are
trivial by the functional equation `riemannZeta_one_sub` and the non-vanishing of `ζ` on
`re s ≥ 1`.

`fc_density_hypothesis_of_alpoge` is only a reduction: Alpöge's ERH together with the bound
`N(1/2, T) ≤ C T^(1+ε)` on the zeros `1/2 + iγ`, `0 < γ ≤ T`, implies the Density Hypothesis,
because under RH `N(σ, T) = 0` for `σ > 1/2`. The zero-count bound (unconditionally
`N(T) = O(T log T)`, Riemann–von Mangoldt) is an explicit hypothesis and is NOT proved here.
-/

/-! ## 1. Formal Conjectures -/

namespace FC

namespace RiemannHypothesis

/-- The **Riemann Hypothesis** (Formal Conjectures `RiemannHypothesis.riemannHypothesis`). -/
def riemannHypothesis_statement : Prop := RiemannHypothesis

end RiemannHypothesis

namespace Complex

/-- The multiplicity-weighted count of zeros of `f : ℂ → ℂ` in `S : Set ℂ`, summing
`analyticOrderNatAt f s` over `s ∈ S`. Points where `f s ≠ 0` or `f` is not analytic contribute
`0`. -/
noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

end Complex

namespace DensityHypothesis

/-- Multiplicity-weighted count $N(\sigma, T)$ of zeros of $\zeta(s)$ inside
$\{s \in \mathbb{C} \mid \sigma \le \operatorname{Re}(s) \le 1 \text{ and } 0 <
\operatorname{Im}(s) \le T\}$ (half the symmetric count $|\operatorname{Im}(s)| \le T$). -/
noncomputable abbrev zetaZeroCount (σ T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

/-- Density Hypothesis (Formal Conjectures `DensityHypothesis.density_hypothesis_zeta_zeros`). -/
def density_hypothesis_zeta_zeros_statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)

end DensityHypothesis

end FC

/-! ## 2. Alpöge -/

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

/-! ## Sutherland's identity-theorem lemma (verbatim) -/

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

end ERHBridge

/-! ## Bridge theorems -/

namespace RHBridge

open NumberField

/-- The ideal norm is preserved by the ring isomorphism `𝓞 ℚ ≃+* ℤ`. -/
theorem absNorm_map_ringOfIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (I.map Rat.ringOfIntegersEquiv) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (I.map Rat.ringOfIntegersEquiv)
    Rat.ringOfIntegersEquiv rfl).toEquiv).symm

/-- Every `n : ℕ` is the norm of exactly one ideal of `𝓞 ℚ` (for `n = 0`, the zero ideal). -/
theorem card_ideal_absNorm_eq (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  set e := Rat.ringOfIntegersEquiv
  have hmap (I : Ideal (𝓞 ℚ)) (hI : Ideal.absNorm I = n) :
      I.map e = Ideal.span {(n : ℤ)} := by
    rw [← Int.ideal_span_absNorm_eq_self (I.map e), absNorm_map_ringOfIntegersEquiv, hI]
  have hcomap (I : Ideal (𝓞 ℚ)) : (I.map e).comap e = I :=
    Ideal.comap_map_of_bijective _ e.bijective
  let I₀ : Ideal (𝓞 ℚ) := (Ideal.span {(n : ℤ)}).comap e
  have hI₀ : I₀.map e = Ideal.span {(n : ℤ)} := Ideal.map_comap_of_surjective _ e.surjective _
  have hnorm : Ideal.absNorm I₀ = n := by
    rw [← absNorm_map_ringOfIntegersEquiv, hI₀, Ideal.absNorm_span_singleton]
    simp
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨I₀, hnorm⟩, fun ⟨I, hI⟩ => ?_⟩
  ext1
  simp only
  rw [← hcomap I, hmap I hI]

/-- The Dedekind zeta function of `ℚ` is the Riemann zeta function on `re s > 1`. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} _ => ?_) s
  simp [card_ideal_absNorm_eq n]

/-- `ζ` has no zeros with `re s ≤ 0` other than the trivial zeros. -/
theorem riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  by_cases hs0 : s = 0
  · rw [hs0, riemannZeta_zero]
    norm_num
  set u := 1 - s with hu
  have hure : 1 ≤ u.re := by simp [hu]; linarith
  have hupos : 0 < u.re := by linarith
  have hu1 : u ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h + hu
  have hun : ∀ n : ℕ, u ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hfe := riemannZeta_one_sub hun hu1
  have hsu : 1 - u = s := by simp [hu]
  rw [hsu] at hfe
  rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
  · refine (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_).mpr ?_
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · exact Complex.Gamma_ne_zero_of_re_pos hupos
  · intro hcos
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have huk : u = 2 * k + 1 := by
      have : (Real.pi : ℂ) * u = Real.pi * (2 * k + 1) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi this
    have hsk : s = -2 * k := by linear_combination hu - huk
    have hkre : (k : ℝ) ≥ 0 := by
      have := congrArg Complex.re hsk
      simp at this
      linarith
    have hk1 : 1 ≤ k := by
      have hk0 : 0 ≤ k := by exact_mod_cast hkre
      rcases hk0.lt_or_eq with h | h
      · omega
      · exact absurd (by rw [hsk, ← h]; simp) hs0
    apply htriv
    refine ⟨(k - 1).toNat, ?_⟩
    rw [hsk]
    have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
      exact_mod_cast this
    rw [hc]
    ring
  · exact riemannZeta_ne_zero_of_one_le_re hure

/-- Alpöge's ERH implies the Riemann Hypothesis (Formal Conjectures
`RiemannHypothesis.riemannHypothesis`, i.e. Mathlib's `RiemannHypothesis`). -/
theorem fc_riemannHypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement) :
    FC.RiemannHypothesis.riemannHypothesis_statement := by
  obtain ⟨Z, hZ, hZeq, hzero⟩ := h ℚ
  intro s hs htriv hs1
  have hW : DifferentiableOn ℂ (fun t : ℂ ↦ (t - 1) * riemannZeta t) {1}ᶜ := fun t ht =>
    (((differentiableAt_id).sub_const 1).mul
      (differentiableAt_riemannZeta ht)).differentiableWithinAt
  have key := ERHBridge.eqOn_compl_one (fun t : ℂ ↦ (t - 1) * riemannZeta t) Z _
    hZ.differentiableOn (fun t ht => by rw [hZeq t ht, dedekindZeta_rat ht]) hW
    (fun _ _ => rfl) hs1
  by_cases h0 : 0 < s.re
  · exact hzero s h0 (by rw [key]; simp [hs])
  · exact absurd hs (riemannZeta_ne_zero_of_re_nonpos (not_lt.mp h0) htriv)

open FC.DensityHypothesis in
/-- Under RH, `ζ` has no zeros with `re s > 1/2` and `im s > 0`, so `N(σ, T) = 0` for
`σ > 1/2`. -/
theorem zetaZeroCount_eq_zero_of_rh (hRH : RiemannHypothesis) {σ T : ℝ} (hσ : 1 / 2 < σ) :
    zetaZeroCount σ T = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hne : riemannZeta s ≠ 0 := by
    intro h0
    have him : s.im ≠ 0 := hs.2.2.1.ne'
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      apply him
      simp
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at him
    have := hRH s h0 htriv hs1
    linarith [hs.1]
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hne)]

open FC.DensityHypothesis in
/-- **Reduction.** Alpöge's ERH plus `N(1/2, T) ≪_ε T^(1+ε)` implies the Density Hypothesis
(Formal Conjectures `DensityHypothesis.density_hypothesis_zeta_zeros`). The zero-count bound
`hN` is an explicit, unproved hypothesis. -/
theorem fc_density_hypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (hN : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount (1 / 2) T : ℝ) ≤ C * T ^ (1 + ε)) :
    density_hypothesis_zeta_zeros_statement := by
  have hRH : RiemannHypothesis := fc_riemannHypothesis_of_alpoge h
  intro ε hε
  obtain ⟨C, hC, hCT⟩ := hN ε hε
  refine ⟨C, hC, fun σ T hσ _ hT => ?_⟩
  rcases hσ.lt_or_eq with hσ' | rfl
  · rw [zetaZeroCount_eq_zero_of_rh hRH hσ', Nat.cast_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  · convert hCT T hT using 3
    ring

end RHBridge

#print axioms ERHBridge.eqOn_compl_one
#print axioms RHBridge.absNorm_map_ringOfIntegersEquiv
#print axioms RHBridge.card_ideal_absNorm_eq
#print axioms RHBridge.dedekindZeta_rat
#print axioms RHBridge.riemannZeta_ne_zero_of_re_nonpos
#print axioms RHBridge.fc_riemannHypothesis_of_alpoge
#print axioms RHBridge.zetaZeroCount_eq_zero_of_rh
#print axioms RHBridge.fc_density_hypothesis_of_alpoge
