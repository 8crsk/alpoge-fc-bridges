import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `DedekindConjecture`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `DedekindConjectureNV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DedekindConjecture

open NumberField

def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

def Statement : Prop := Quotient ∧ Compositum

end DedekindConjecture

-- ===================== sanity suite =====================

namespace DedekindConjectureNV

open DedekindConjecture NumberField

abbrev QBar := AlgebraicClosure ℚ

/-! ### `dedekindZeta ℚ` (helpers copied from the ERH suite) -/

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

theorem card_ideals_rat (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨Ideal.span {algebraMap ℤ (𝓞 ℚ) (n : ℤ)}, by rw [absNorm_span_int]; simp⟩, ?_⟩
  rintro ⟨I, hI⟩
  apply Subtype.ext
  simp only
  rw [ideal_eq_span_absNorm I, hI]

theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [card_ideals_rat n hn]

theorem dedekindZeta_rat_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s ≠ 0 := by
  rw [dedekindZeta_rat hs]; exact riemannZeta_ne_zero_of_one_lt_re hs

/-- `dedekindZeta K` is not identically zero on `re s > 1` (class number formula), for every
number field `K`; so the identities in the statement are not satisfied by the junk value `0`. -/
theorem exists_dedekindZeta_ne_zero (K : Type) [Field K] [NumberField K] :
    ∃ s : ℂ, 1 < s.re ∧ dedekindZeta K s ≠ 0 := by
  have hT := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres : ((dedekindZeta_residue K : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  obtain ⟨s, hs1, hs2⟩ := ((hT.eventually_ne hres).and self_mem_nhdsWithin).exists
  refine ⟨s, by simpa using hs2, fun h => hs1 ?_⟩
  rw [h, mul_zero]

/-! ### Uniqueness of the witness `g` -/

/-- Two entire functions agreeing on `re s > 1` coincide. -/
theorem entire_unique {g₁ g₂ : ℂ → ℂ} (h₁ : Differentiable ℂ g₁) (h₂ : Differentiable ℂ g₂)
    (h : ∀ s : ℂ, 1 < s.re → g₁ s = g₂ s) : g₁ = g₂ := by
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have := (h₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (h₂.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (2 : ℂ))
    (by filter_upwards [hU] with s hs; exact h s hs)
  funext s
  exact this (Set.mem_univ s)

/-- For `k = ℚ`, the `g` of `Quotient` is unique (when it exists). -/
theorem quotient_rat_unique (K : Type) [Field K] [NumberField K] (g₁ g₂ : ℂ → ℂ)
    (h₁ : Differentiable ℂ g₁) (h₂ : Differentiable ℂ g₂)
    (e₁ : ∀ s : ℂ, 1 < s.re → g₁ s * dedekindZeta ℚ s = dedekindZeta K s)
    (e₂ : ∀ s : ℂ, 1 < s.re → g₂ s * dedekindZeta ℚ s = dedekindZeta K s) : g₁ = g₂ :=
  entire_unique h₁ h₂ fun s hs => mul_right_cancel₀ (dedekindZeta_rat_ne_zero hs) ((e₁ s hs).trans (e₂ s hs).symm)

/-- For `k = ℚ`, the `g` of `Quotient` is not identically zero. -/
theorem quotient_rat_g_ne_zero (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ)
    (e : ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta K s) : ∃ s, g s ≠ 0 := by
  obtain ⟨s, hs, hK⟩ := exists_dedekindZeta_ne_zero K
  refine ⟨s, fun h0 => hK ?_⟩
  rw [← e s hs, h0, zero_mul]

/-- **Teeth.** For `k = K = ℚ` the witness `g` is forced to be the constant `1`. -/
theorem quotient_rat_rat_forces_one (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (e : ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta ℚ s) : g = fun _ => 1 :=
  quotient_rat_unique ℚ g (fun _ => 1) hg (differentiable_const 1) e fun s _ => one_mul _

/-! ### Concrete instances of the bodies -/

/-- The body of `Quotient` holds for `k = K` (identity algebra) with `g = 1`. -/
theorem quotient_refl (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * dedekindZeta K s = dedekindZeta K s :=
  ⟨fun _ => 1, differentiable_const 1, fun _ _ => one_mul _⟩

theorem zeta_congr {L L' : IntermediateField ℚ QBar} (h : L = L') [NumberField L] [NumberField L']
    (s : ℂ) : dedekindZeta L s = dedekindZeta L' s := by
  subst h; rfl

/-- The body of `Compositum` holds when `K ≤ M` (then `K ⊔ M = M`, `K ⊓ M = K`) with `g = 1`. -/
theorem compositum_of_le (K M : IntermediateField ℚ QBar) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] (h : K ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  refine ⟨fun _ => 1, differentiable_const 1, fun s _ => ?_⟩
  rw [zeta_congr (sup_eq_right.mpr h), zeta_congr (inf_eq_left.mpr h)]
  ring

/-- The instance hypotheses of `Compositum` are satisfiable (`K = M = ⊥`). -/
theorem numberField_bot : NumberField (⊥ : IntermediateField ℚ QBar) where
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; norm_num)

theorem compositum_hyps_satisfiable : ∃ K M : IntermediateField ℚ QBar,
    NumberField K ∧ NumberField M ∧ NumberField ↥(K ⊔ M) ∧ NumberField ↥(K ⊓ M) := by
  refine ⟨⊥, ⊥, numberField_bot, numberField_bot, ?_, ?_⟩
  · rw [sup_idem]; exact numberField_bot
  · rw [inf_idem]; exact numberField_bot

end DedekindConjectureNV

#print axioms DedekindConjectureNV.dedekindZeta_rat
#print axioms DedekindConjectureNV.dedekindZeta_rat_ne_zero
#print axioms DedekindConjectureNV.exists_dedekindZeta_ne_zero
#print axioms DedekindConjectureNV.entire_unique
#print axioms DedekindConjectureNV.quotient_rat_unique
#print axioms DedekindConjectureNV.quotient_rat_g_ne_zero
#print axioms DedekindConjectureNV.quotient_rat_rat_forces_one
#print axioms DedekindConjectureNV.quotient_refl
#print axioms DedekindConjectureNV.zeta_congr
#print axioms DedekindConjectureNV.compositum_of_le
#print axioms DedekindConjectureNV.numberField_bot
#print axioms DedekindConjectureNV.compositum_hyps_satisfiable
