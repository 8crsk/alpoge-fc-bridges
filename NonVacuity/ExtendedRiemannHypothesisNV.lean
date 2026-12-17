import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `ExtendedRiemannHypothesis`

Main results (namespace `ExtendedRiemannHypothesisNV`):
* `card_ideals_rat`, `dedekindZeta_rat`: Mathlib's `dedekindZeta ℚ` is `riemannZeta` on `re s > 1`.
* `dedekindZeta_rat_junk`: outside `re s > 1` Mathlib's `dedekindZeta ℚ` is the junk value `0`;
  the statement only evaluates `dedekindZeta` on `re s > 1`, so this junk is never used.
* `Z_unique`: the `Z` in the statement is unique, so `∃ Z` is not a loophole.
* `riemannHypothesis_of_statement`: the statement implies Mathlib's `RiemannHypothesis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis

namespace ExtendedRiemannHypothesisNV

open NumberField Complex ExtendedRiemannHypothesis
open scoped Real

/-! ### Ideals of `𝓞 ℚ` and `dedekindZeta ℚ` -/

theorem algebraMap_int_surjective : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
  intro x
  refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
  have : (algebraMap ℤ (𝓞 ℚ)) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) := RingHom.ext_int _ _
  rw [this, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

theorem absNorm_span_int (m : ℤ) :
    Ideal.absNorm (Ideal.span {algebraMap ℤ (𝓞 ℚ) m}) = m.natAbs := by
  rw [Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Module.finrank_self, pow_one]

theorem ideal_eq_span_absNorm (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {algebraMap ℤ (𝓞 ℚ) (Ideal.absNorm I : ℤ)} := by
  set J := I.comap (algebraMap ℤ (𝓞 ℚ))
  have hIJ : I = J.map (algebraMap ℤ (𝓞 ℚ)) :=
    (Ideal.map_comap_of_surjective _ algebraMap_int_surjective I).symm
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hI : I = Ideal.span {algebraMap ℤ (𝓞 ℚ) g} := by
    rw [hIJ, hg, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  have hn : Ideal.absNorm I = g.natAbs := by rw [hI, absNorm_span_int]
  conv_lhs => rw [hI]
  rw [hn, Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs g).map (algebraMap ℤ (𝓞 ℚ))

/-- Exactly one ideal of `𝓞 ℚ` has norm `n`, for `n ≠ 0`. -/
theorem card_ideals_rat (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨Ideal.span {algebraMap ℤ (𝓞 ℚ) (n : ℤ)}, by rw [absNorm_span_int]; simp⟩, ?_⟩
  rintro ⟨I, hI⟩
  apply Subtype.ext
  simp only
  rw [ideal_eq_span_absNorm I, hI]

/-- Mathlib's `dedekindZeta ℚ` agrees with `riemannZeta` on `re s > 1`. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [card_ideals_rat n hn]

/-- Junk value: for `re s ≤ 1`, Mathlib's `dedekindZeta ℚ s = 0`. The statement never evaluates
`dedekindZeta` there. -/
theorem dedekindZeta_rat_junk {s : ℂ} (hs : s.re ≤ 1) : dedekindZeta ℚ s = 0 := by
  have h1 : dedekindZeta ℚ s = LSeries 1 s := by
    rw [dedekindZeta]
    apply LSeries_congr
    intro n hn
    simp [card_ideals_rat n hn]
  rw [h1, LSeries]
  exact tsum_eq_zero_of_not_summable (fun h => by
    have := (LSeriesSummable_one_iff).mp h
    linarith)

/-! ### Uniqueness of `Z` -/

/-- Identity theorem on `ℂ ∖ {1}` (copied from Sutherland's `ERHBridge.eqOn_compl_one`). -/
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

/-- The `Z` of the statement is uniquely determined, for every number field. -/
theorem Z_unique (F : Type) [Field F] [NumberField F] (Z W : ℂ → ℂ)
    (hZ : Differentiable ℂ Z) (hW : Differentiable ℂ W)
    (hZe : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s)
    (hWe : ∀ s : ℂ, 1 < s.re → W s = (s - 1) * dedekindZeta F s) : Z = W := by
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have := (hZ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hW.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (2 : ℂ))
    (by filter_upwards [hU] with s hs; rw [hZe s hs, hWe s hs])
  funext s
  exact this (Set.mem_univ s)

/-! ### The statement implies the Riemann hypothesis -/

/-- `ζ` has no zeros with `re s ≤ 0` other than the trivial zeros. -/
theorem riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hre : s.re ≤ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  by_cases h0 : s = 0
  · rw [h0, riemannZeta_zero]; norm_num
  set w := 1 - s with hw
  have hs : s = 1 - w := by rw [hw]; ring
  have hwre : 1 ≤ w.re := by rw [hw, sub_re, one_re]; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hw1 : w ≠ 1 := by
    intro h; apply h0; rw [hs, h]; ring
  rw [hs, riemannZeta_one_sub hwn hw1]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
    (Complex.Gamma_ne_zero hwn)) ?_) (riemannZeta_ne_zero_of_one_le_re hwre)
  · intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact mul_ne_zero two_ne_zero hpi h.1
  · intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hmul : (π : ℂ) * (w - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    have hwk : w = 2 * k + 1 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hpi
      · exact sub_eq_zero.mp h
    have hsk : s = -2 * (k : ℂ) := by rw [hs, hwk]; ring
    have hkre : (0 : ℝ) ≤ k := by
      have := congrArg Complex.re hsk
      simp at this
      linarith
    have hk0 : k ≠ 0 := by
      rintro rfl; apply h0; simpa using hsk
    have hk1 : 1 ≤ k := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast hkre
      omega
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
    exact htriv ⟨n, by rw [hsk]; push_cast; ring⟩

/-- **Teeth.** Alpöge's ERH statement implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_statement (h : Statement) : RiemannHypothesis := by
  obtain ⟨Z, hZ, hZeq, hzero⟩ := h ℚ
  intro s hs htriv hs1
  have hW : DifferentiableOn ℂ (fun t : ℂ => (t - 1) * riemannZeta t) {1}ᶜ := fun t ht =>
    (((differentiableAt_id).sub_const 1).mul (differentiableAt_riemannZeta ht)).differentiableWithinAt
  have key := eqOn_compl_one (fun t : ℂ => (t - 1) * riemannZeta t) Z _ hZ.differentiableOn
    (fun t ht => by rw [hZeq t ht, dedekindZeta_rat ht]) hW (fun t _ => rfl)
    (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
  have hZs : Z s = 0 := by rw [key]; simp [hs]
  by_cases hre : 0 < s.re
  · exact hzero s hre hZs
  · exact absurd hs (riemannZeta_ne_zero_of_re_nonpos (not_lt.mp hre) htriv)

/-- Hypotheses satisfiable: `ℚ` is a number field (so the `∀ F` is not vacuous). -/
theorem rat_numberField : NumberField ℚ := inferInstance

end ExtendedRiemannHypothesisNV

#print axioms ExtendedRiemannHypothesisNV.algebraMap_int_surjective
#print axioms ExtendedRiemannHypothesisNV.absNorm_span_int
#print axioms ExtendedRiemannHypothesisNV.ideal_eq_span_absNorm
#print axioms ExtendedRiemannHypothesisNV.card_ideals_rat
#print axioms ExtendedRiemannHypothesisNV.dedekindZeta_rat
#print axioms ExtendedRiemannHypothesisNV.dedekindZeta_rat_junk
#print axioms ExtendedRiemannHypothesisNV.eqOn_compl_one
#print axioms ExtendedRiemannHypothesisNV.Z_unique
#print axioms ExtendedRiemannHypothesisNV.riemannZeta_ne_zero_of_re_nonpos
#print axioms ExtendedRiemannHypothesisNV.riemannHypothesis_of_statement
#print axioms ExtendedRiemannHypothesisNV.rat_numberField
