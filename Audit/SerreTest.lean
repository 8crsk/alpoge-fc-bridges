import Mathlib

namespace FC.SerreUniformity

def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

open scoped Classical in
def HasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    ∀ P : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val = (f P).val

def serre_uniformity_statement : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p

def bound_37_statement : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p → HasFullTorsionAction E p

end FC.SerreUniformity

section AlpogeCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real

open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open WeierstrassCurve Polynomial

open scoped Classical

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
    c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)

def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)

end SerreUniformityQuestion

end AlpogeCopy

namespace W2Test

open SerreUniformityQuestion SerreUniformityQuestion.GaloisImages

/-- Every additive equivalence on a `ZMod p`-module is `ZMod p`-linear. -/
def addEquivToZModLinearEquiv {p : ℕ} {M N : Type*}
    [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup N] [Module (ZMod p) N]
    (f : M ≃+ N) : M ≃ₗ[ZMod p] N :=
  { f with
    map_smul' := fun c x => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
      simp only [RingHom.id_apply, Int.cast_smul_eq_zsmul]
      exact map_zsmul f k x }

/-- Part A: Alpöge's `Full E p` implies FC's `HasFullTorsionAction E p`. -/
theorem hasFullTorsionAction_of_full (E : WeierstrassCurve ℚ) (p : ℕ)
    (hfull : Full E p) : FC.SerreUniformity.HasFullTorsionAction E p := by
  classical
  rcases hfull with ⟨e, he_inj, he_surj, he_gal⟩
  intro f
  let T := AddSubgroup.torsionBy (Points E) (p : ℤ)
  have he_mem : ∀ v : Fin 2 → ZMod p, e v ∈ T := by
    intro v
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    have hv : p • v = 0 := by
      ext i
      simp [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul (ZMod p)]
    rw [hv, map_zero]
  let toT : (Fin 2 → ZMod p) →+ T := e.codRestrict T he_mem
  have htoT_bij : Function.Bijective toT := by
    refine ⟨fun v₁ v₂ h => he_inj (congrArg Subtype.val h), fun P => ?_⟩
    have hP : p • P.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.2
    obtain ⟨v, hv⟩ := he_surj P.val hP
    exact ⟨v, Subtype.ext hv⟩
  let eT : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective toT htoT_bij
  have heT_apply : ∀ v, (eT v).val = e v := fun _ => rfl
  let fV : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := (eT.trans f).trans eT.symm
  let fL : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) := addEquivToZModLinearEquiv fV
  let g : GL (Fin 2) (ZMod p) :=
    Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin 2 → ZMod p)).symm fL)
  obtain ⟨σ, hσ⟩ := he_gal g
  refine ⟨σ, fun P => ?_⟩
  let v := eT.symm P
  have hvP : eT v = P := eT.apply_symm_apply P
  have hev : e v = P.val := by rw [← heT_apply, hvP]
  have hgv : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = fV v := by
    change (Matrix.GeneralLinearGroup.toLin g).1 v = fV v
    rw [show Matrix.GeneralLinearGroup.toLin g =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin 2 → ZMod p)).symm fL from
      Matrix.GeneralLinearGroup.toLin.apply_symm_apply _]
    rfl
  have hefV : e (fV v) = (f P).val := by
    rw [← heT_apply]
    dsimp [fV]
    rw [eT.apply_symm_apply, hvP]
  rw [← hev]
  simpa [arithmeticAction, hgv, hefV] using hσ v

/-- Clean classical hypothesis H: any complex lattice admitting CM whose analytic
`j`-invariant `1728 * g₂³ / (g₂³ - 27 * g₃²)` is rational has `j ∈ cmJInvariants`. -/
def RationalCMLatticeJClassification : Prop :=
  ∀ (L : PeriodPair) (q : ℚ),
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 →
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (q : ℂ) →
    (∃ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) ∧ ∀ n : ℤ, α ≠ n) →
    q ∈ FC.SerreUniformity.cmJInvariants

theorem withoutCM_of_j_notMem (hCM : RationalCMLatticeJClassification)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ FC.SerreUniformity.cmJInvariants) :
    WithoutComplexMultiplication E := by
  intro σ L ⟨hg₂, hg₃⟩ α hα
  by_contra! hnotZ
  apply hj
  have hσ : σ = Rat.castHom ℂ := Subsingleton.elim _ _
  have hc₄ : (E.map σ).c₄ = (E.c₄ : ℂ) := by rw [WeierstrassCurve.map_c₄, hσ]; rfl
  have hc₆ : (E.map σ).c₆ = (E.c₆ : ℂ) := by rw [WeierstrassCurve.map_c₆, hσ]; rfl
  rw [hc₄] at hg₂
  rw [hc₆] at hg₃
  have hΔ0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have hΔC : (E.Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ0
  have hcrel : (1728 : ℂ) * (E.Δ : ℂ) = (E.c₄ : ℂ) ^ 3 - (E.c₆ : ℂ) ^ 2 := by
    exact_mod_cast E.c_relation
  have hLΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (E.Δ : ℂ) := by
    rw [hg₂, hg₃]
    linear_combination -hcrel / 1728
  have hLΔ_ne : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [hLΔ]; exact hΔC
  have hj_eq : 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (E.j : ℂ) := by
    rw [hLΔ, hg₂, WeierstrassCurve.j_eq, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow]
    field_simp [hΔC]
    ring
  exact hCM L E.j hLΔ_ne hj_eq ⟨α, hα, hnotZ⟩

theorem not_dvd_discr_rat {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ NumberField.discr ℚ := by
  rw [NumberField.discr_rat]
  exact_mod_cast hp.not_dvd_one

/-- Conditional bridge from `SerreUniformityRatAbove B`. -/
theorem fc_of_ratAbove {B : ℕ} (h : SerreUniformityRatAbove B)
    (hCM : RationalCMLatticeJClassification) :
    FC.SerreUniformity.serre_uniformity_statement := by
  refine ⟨B, fun E _ hj p hp hBp => ?_⟩
  apply hasFullTorsionAction_of_full
  obtain ⟨e, ⟨he_inj, he_surj⟩, he_gal⟩ :=
    h E p E.isUnit_Δ.ne_zero (withoutCM_of_j_notMem hCM E hj) hp hBp
  exact ⟨e, he_inj, he_surj, fun g => he_gal g⟩

/-- Conditional bridge from `LargeImageAbove c`. -/
theorem fc_of_largeImageAbove {c : ℕ} (h : LargeImageAbove c)
    (hCM : RationalCMLatticeJClassification) :
    FC.SerreUniformity.serre_uniformity_statement := by
  refine ⟨c * Module.finrank ℚ ℚ ^ 4, fun E _ hj p hp hcp => ?_⟩
  apply hasFullTorsionAction_of_full
  exact (h ℚ E (withoutCM_of_j_notMem hCM E hj) p hp hcp).2 (not_dvd_discr_rat hp)

/-- Conditional bridge from `StrongUniformity`. -/
theorem fc_of_strongUniformity (h : StrongUniformity)
    (hCM : RationalCMLatticeJClassification) :
    FC.SerreUniformity.serre_uniformity_statement := by
  refine ⟨2 ^ 2 ^ 2 ^ (360 * Module.finrank ℚ ℚ ^ 2 + 13), fun E _ hj p hp hBp => ?_⟩
  apply hasFullTorsionAction_of_full
  obtain ⟨e, ⟨he_inj, he_surj⟩, he_gal⟩ :=
    h ℚ E p E.isUnit_Δ.ne_zero (withoutCM_of_j_notMem hCM E hj) hp hBp
  exact ⟨e, he_inj, he_surj, fun g => he_gal g (Or.inr (not_dvd_discr_rat hp))⟩

/-- Conditional bridge from `SerreUniformity`. -/
theorem fc_of_serreUniformity (h : SerreUniformity)
    (hCM : RationalCMLatticeJClassification) :
    FC.SerreUniformity.serre_uniformity_statement := by
  refine ⟨2 ^ 2 ^ (252500 * 2 ^ Module.finrank ℚ ℚ + 8) *
      (2 + Nat.log 2 (NumberField.discr ℚ).natAbs) ^ 120, fun E _ hj p hp hBp => ?_⟩
  apply hasFullTorsionAction_of_full
  obtain ⟨e, ⟨he_inj, he_surj⟩, he_gal⟩ :=
    h ℚ E p E.isUnit_Δ.ne_zero (withoutCM_of_j_notMem hCM E hj) hp hBp (not_dvd_discr_rat hp)
  exact ⟨e, he_inj, he_surj, he_gal⟩

/-- Conditional bridge from full `SerreUniformityQuestion.Statement`. -/
theorem fc_serre_uniformity_of_alpoge (h : SerreUniformityQuestion.Statement)
    (hCM : RationalCMLatticeJClassification) :
    FC.SerreUniformity.serre_uniformity_statement :=
  fc_of_ratAbove h.2.2.2 hCM

end W2Test

#print axioms W2Test.hasFullTorsionAction_of_full
#print axioms W2Test.fc_serre_uniformity_of_alpoge
#print axioms W2Test.fc_of_largeImageAbove
#print axioms W2Test.fc_of_strongUniformity
#print axioms W2Test.fc_of_serreUniformity
