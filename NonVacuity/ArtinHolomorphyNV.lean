import Mathlib

/-!
# Non-vacuity / sanity suite for Alpöge's `ArtinHolomorphy`

Verbatim copy of the statement file (only `import Mathlib` header normalised and the sorry'd
`theorem statement` dropped), followed by sanity lemmas in namespace `ArtinHolomorphyNV`.
-/
namespace ArtinHolomorphy

namespace ArtinLSeries

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

end

end ArtinLSeries

def Statement : Prop :=
  ArtinLSeries.ArtinConjecture

end ArtinHolomorphy

-- ===================== sanity suite =====================

namespace ArtinHolomorphyNV

open ArtinHolomorphy ArtinHolomorphy.ArtinLSeries NumberField IsDedekindDomain

/-! ### The hypotheses of `ArtinConjecture` are satisfiable: `χ₄` on `Gal(ℚ(i)/ℚ)` -/

abbrev L4 := CyclotomicField 4 ℚ

instance isCyc4 : IsCyclotomicExtension {4} ℚ L4 := CyclotomicField.isCyclotomicExtension 4 ℚ

instance : IsGalois ℚ L4 := IsCyclotomicExtension.isGalois {4} ℚ L4

noncomputable def galEquiv : (L4 ≃ₐ[ℚ] L4) ≃* (ZMod 4)ˣ :=
  IsCyclotomicExtension.autEquivPow L4 (Polynomial.cyclotomic.irreducible_rat (by norm_num))

/-- The character `χ₄ ∘ (Gal(ℚ(ζ₄)/ℚ) ≅ (ℤ/4)ˣ)`, with values in `ℂˣ`. -/
noncomputable def χ : (L4 ≃ₐ[ℚ] L4) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (ZMod.χ₄.toUnitHom.comp galEquiv.toMonoidHom)

/-- The corresponding one-dimensional representation on `V = ℂ`. -/
noncomputable def ρ : Representation ℂ (L4 ≃ₐ[ℚ] L4) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

theorem ρ_apply (g : L4 ≃ₐ[ℚ] L4) (v : ℂ) : ρ g v = (χ g : ℂ) * v := by
  simp [ρ, Module.algebraMap_end_apply]

theorem χ_apply (g : L4 ≃ₐ[ℚ] L4) : (χ g : ℂ) = ((ZMod.χ₄ (galEquiv g : ZMod 4) : ℤ) : ℂ) := by
  simp [χ]

theorem ρ_nontrivial : ∃ g, ρ g ≠ 1 := by
  obtain ⟨g, hg⟩ := galEquiv.surjective (ZMod.unitOfCoprime 3 (by norm_num))
  refine ⟨g, fun h => ?_⟩
  have h1 := congrArg (fun f : Module.End ℂ ℂ => f 1) h
  simp only [ρ_apply, mul_one, Module.End.one_apply] at h1
  rw [χ_apply, hg, ZMod.coe_unitOfCoprime, ZMod.χ₄_nat_three_mod_four (by norm_num)] at h1
  norm_num at h1

theorem ρ_irreducible (W : Submodule ℂ ℂ) (_ : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  Ideal.eq_bot_or_top W

/-- All hypotheses of `ArtinConjecture` hold for `K = ℚ`, `L = ℚ(ζ₄)`, `V = ℂ`, `ρ = χ₄`. -/
theorem artin_hyps_satisfiable : Nontrivial ℂ ∧
    (∀ W : Submodule ℂ ℂ, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) ∧ ∃ g, ρ g ≠ 1 :=
  ⟨inferInstance, ρ_irreducible, ρ_nontrivial⟩

/-- Hence the statement is not vacuous: it yields Euler factors and an entire Euler product for
`L(s, χ₄)`. -/
theorem statement_applies (h : Statement) :
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) :=
  h ℚ L4 ℂ ρ inferInstance ρ_irreducible ρ_nontrivial

end ArtinHolomorphyNV

#print axioms ArtinHolomorphyNV.ρ_apply
#print axioms ArtinHolomorphyNV.χ_apply
#print axioms ArtinHolomorphyNV.ρ_nontrivial
#print axioms ArtinHolomorphyNV.ρ_irreducible
#print axioms ArtinHolomorphyNV.artin_hyps_satisfiable
#print axioms ArtinHolomorphyNV.statement_applies
