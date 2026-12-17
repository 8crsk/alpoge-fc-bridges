import Mathlib

/-!
# Bridge: Alpöge's `SerreUniformityQuestion.Statement` and the Formal Conjectures Serre uniformity statement

* `FC.SerreUniformity`: copies of `SerreUniformity.cmJInvariants`,
  `SerreUniformity.HasFullTorsionAction` and of the statements of `SerreUniformity.serre_uniformity`
  and `SerreUniformity.serre_uniformity.variants.bound_37` from
  FormalConjectures/Paper/SerreUniformity.lean (formal-conjectures @ dafc97c4; each sorry'd
  theorem turned into a `def … : Prop`). The variant `bound_37` is not bridged: it asks for the
  explicit bound 37, far below Alpöge's bounds.
* `SerreUniformityQuestion`: copy of the definitions and `Statement` from
  statements_only/SerreUniformityQuestion.lean.
* `SerreUniformityBridge`: the bridge uses the conjunct `SerreUniformityRatAbove (2 ^ 2 ^ 161)`.
  The two statements encode "non-CM" differently: FC by `E.j ∉ cmJInvariants`, Alpöge by
  "every complex lattice with invariants `g₂ = c₄/12`, `g₃ = c₆/216` has only integral
  multipliers". Passing from the first to the second is the classical theorem that a CM lattice
  with rational `j`-invariant has one of the thirteen class-number-one `j`-invariants (theory of
  complex multiplication plus Heegner–Baker–Stark), which is not in Mathlib. It is isolated as the
  hypothesis `SerreUniformityBridge.CMRationalJInvariant`, and the bridge is conditional on it.
-/

namespace FC.SerreUniformity

/--
The thirteen rational CM $j$-invariants.
-/
def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

open scoped Classical in
/--
Every additive automorphism of $E[p]$ is induced by a Galois automorphism.
For elliptic $E$ and prime $p$, this means that the mod-$p$ representation is surjective.
-/
def HasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    ∀ P : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val = (f P).val

/--
**Serre's uniformity question over $\mathbb{Q}$** [Ser72, Lem17]: is there a bound
$C$ such that every non-CM elliptic curve over $\mathbb{Q}$ has surjective mod-$p$
Galois representation for every prime $p > C$?
-/
def serre_uniformity_statement : Prop :=
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p

/--
**Serre's uniformity conjecture over $\mathbb{Q}$, explicit form**: the bound $C = 37$
works, i.e. every non-CM elliptic curve over $\mathbb{Q}$ has surjective mod-$p$ Galois
representation for every prime $p > 37$. From the introduction of [Lem17]: "This conjecture
remains open today, but, over the last forty years, there has been a lot of progress towards
a proof for $K = \mathbb{Q}$ — it is believed that, in this case, $p_K = 37$."
-/
def serre_uniformity.variants.bound_37_statement : Prop :=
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

namespace SerreUniformityBridge

open WeierstrassCurve

/--
**Hypothesis `H`** (classical, not in Mathlib): a complex lattice with a non-integral multiplier
(i.e. with complex multiplication) whose `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` is rational has
one of the thirteen class-number-one `j`-invariants.

Classically: the multiplier ring is an order `O` in an imaginary quadratic field, `j(L)` has degree
`h(O)` over `ℚ` (main theorem of complex multiplication), so `j(L) ∈ ℚ` forces `h(O) = 1`, and the
thirteen orders of class number one (Heegner–Baker–Stark, plus the four non-maximal ones) have
exactly the `j`-invariants listed in `cmJInvariants`.
-/
def CMRationalJInvariant : Prop :=
  ∀ (L : PeriodPair) (α : ℂ), (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → (∀ n : ℤ, α ≠ n) →
    ∀ q : ℚ, L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 →
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (q : ℂ) →
        q ∈ FC.SerreUniformity.cmJInvariants

/-- A lattice whose invariants are `c₄/12`, `c₆/216` of a rational elliptic curve has the curve's
discriminant as `g₂³ - 27 g₃²` and the curve's `j`-invariant as `1728 g₂³ / (g₂³ - 27 g₃²)`. -/
lemma lattice_disc_j (E : WeierstrassCurve ℚ) [E.IsElliptic] (σ : ℚ →+* ℂ) (L : PeriodPair)
    (h2 : L.g₂ = (E.map σ).c₄ / 12) (h3 : L.g₃ = (E.map σ).c₆ / 216) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (E.Δ : ℂ) ∧
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (E.j : ℂ) := by
  rw [map_c₄, eq_ratCast] at h2
  rw [map_c₆, eq_ratCast] at h3
  have hrel := congrArg (fun x : ℚ => (x : ℂ)) E.c_relation
  push_cast at hrel
  have hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (E.Δ : ℂ) := by
    rw [h2, h3]; linear_combination (-1 / 1728 : ℂ) * hrel
  refine ⟨hdisc, ?_⟩
  have hΔ : (E.Δ : ℂ) ≠ 0 := by
    rw [Rat.cast_ne_zero, ← coe_Δ']; exact Units.ne_zero _
  rw [hdisc, j, Units.val_inv_eq_inv_val, coe_Δ', h2]
  push_cast
  field_simp
  ring

/-- Under `H`, FC's non-CM hypothesis `E.j ∉ cmJInvariants` implies Alpöge's lattice-theoretic
non-CM hypothesis (the antecedent of `SerreUniformityRatAbove`). -/
lemma alpoge_nonCM_of_fc (hH : CMRationalJInvariant) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ FC.SerreUniformity.cmJInvariants) :
    ∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (E.map σ).c₄ / 12 ∧ L.g₃ = (E.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n := by
  intro σ L ⟨h2, h3⟩ α hα
  by_contra hn'
  have hn : ∀ n : ℤ, α ≠ n := fun n hαn => hn' ⟨n, hαn⟩
  obtain ⟨hdisc, hjL⟩ := lattice_disc_j E σ L h2 h3
  have hΔ : (E.Δ : ℂ) ≠ 0 := by
    rw [Rat.cast_ne_zero, ← coe_Δ']; exact Units.ne_zero _
  exact hj (hH L α hα hn E.j (hdisc ▸ hΔ) hjL)

open scoped Classical in
/-- Part A, abstractly: an injective additive map `e : (ZMod p)² → A` onto the `p`-torsion, such
that every matrix in `GL₂(ZMod p)` is realised by some `σ`, makes every additive automorphism of
the `p`-torsion realised by some `σ`. -/
lemma full_torsion_of_GL (p : ℕ) {A S : Type} [AddCommGroup A] (act : S → A → A)
    (e : (Fin 2 → ZMod p) →+ A) (he : Function.Injective e)
    (hr : ∀ T : A, p • T = 0 → T ∈ e.range)
    (hg : ∀ g : GL (Fin 2) (ZMod p), ∃ σ : S,
      ∀ v, act σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)) :
    let T := AddSubgroup.torsionBy A (p : ℤ)
    ∀ f : T ≃+ T, ∃ σ : S, ∀ P : T, act σ P.val = (f P).val := by
  intro T f
  have hmem : ∀ v, e v ∈ T := fun v => by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    simp
  let e₀ : (Fin 2 → ZMod p) →+ T := e.codRestrict T hmem
  have hbij : Function.Bijective e₀ := by
    refine ⟨fun a b h => he (congrArg Subtype.val h), fun P => ?_⟩
    obtain ⟨v, hv⟩ := hr P.val (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
    exact ⟨v, Subtype.ext hv⟩
  let e' : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective e₀ hbij
  let ψ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := (e'.trans f).trans e'.symm
  let L := ψ.toAddMonoidHom.toZModLinearMap p
  let L' := ψ.symm.toAddMonoidHom.toZModLinearMap p
  have h1 : LinearMap.toMatrix' L * LinearMap.toMatrix' L' = 1 := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1; ext v i; simp [L, L']
  have h2 : LinearMap.toMatrix' L' * LinearMap.toMatrix' L = 1 := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1; ext v i; simp [L, L']
  let g : GL (Fin 2) (ZMod p) := ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' L', h1, h2⟩
  obtain ⟨σ, hσe⟩ := hg g
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨v, rfl⟩ := e'.surjective P
  have : (e' v).val = e v := rfl
  rw [this, hσe]
  simp only [g, LinearMap.toMatrix'_mulVec]
  have hψ : e (L v) = (e' (ψ v)).val := rfl
  rw [hψ]
  simp [ψ]

open scoped Classical in
/-- **Bridge (conditional on `H = CMRationalJInvariant`)**: Alpöge's statement, through its
conjunct `SerreUniformityRatAbove (2 ^ 2 ^ 161)`, gives FC's `serre_uniformity` with
`C = 2 ^ 2 ^ 161`. -/
theorem fc_serre_uniformity_of_alpoge_of_H (h : SerreUniformityQuestion.Statement)
    (hH : CMRationalJInvariant) : FC.SerreUniformity.serre_uniformity_statement := by
  obtain ⟨-, -, -, hRat⟩ := h
  refine ⟨2 ^ 2 ^ 161, fun E _ hj p hp hpC => ?_⟩
  have hΔ : E.Δ ≠ 0 := by rw [← coe_Δ']; exact Units.ne_zero _
  obtain ⟨e, ⟨he, hr⟩, hg⟩ := hRat E p hΔ (alpoge_nonCM_of_fc hH E hj) hp hpC
  exact full_torsion_of_GL p
    (fun (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) =>
      Affine.Point.map (W' := E) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)) e he hr hg

open scoped Classical in
/-- **Unconditional partial bridge**: FC's conclusion `HasFullTorsionAction E p` holds, for all
primes `p > 2 ^ 2 ^ 161`, for every rational elliptic curve satisfying Alpöge's lattice non-CM
condition (no `H` needed). -/
theorem fc_full_torsion_of_alpoge_nonCM (h : SerreUniformityQuestion.Statement)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hcm : ∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (E.map σ).c₄ / 12 ∧ L.g₃ = (E.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n)
    (p : ℕ) (hp : p.Prime) (hpC : 2 ^ 2 ^ 161 < p) :
    FC.SerreUniformity.HasFullTorsionAction E p := by
  obtain ⟨-, -, -, hRat⟩ := h
  have hΔ : E.Δ ≠ 0 := by rw [← coe_Δ']; exact Units.ne_zero _
  obtain ⟨e, ⟨he, hr⟩, hg⟩ := hRat E p hΔ hcm hp hpC
  exact full_torsion_of_GL p
    (fun (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) =>
      Affine.Point.map (W' := E) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)) e he hr hg

/-! ### Non-vacuity of FC's hypothesis: the curve 37a1, `y² + y = x³ - x` -/

/-- The curve 37a1: `y² + y = x³ - x`. -/
def E37 : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩

lemma E37_Δ : E37.Δ = 37 := by
  norm_num [E37, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E37.IsElliptic := ⟨by rw [E37_Δ]; norm_num⟩

lemma E37_j : E37.j = 110592 / 37 := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', E37_Δ]
  norm_num [E37, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

/-- FC's non-CM hypothesis holds for 37a1 (so FC's statement is not vacuous on it). -/
theorem E37_j_notMem : E37.j ∉ FC.SerreUniformity.cmJInvariants := by
  rw [E37_j]
  simp only [FC.SerreUniformity.cmJInvariants, Finset.mem_insert, Finset.mem_singleton]
  norm_num

end SerreUniformityBridge

#print axioms SerreUniformityBridge.fc_serre_uniformity_of_alpoge_of_H
#print axioms SerreUniformityBridge.fc_full_torsion_of_alpoge_nonCM
#print axioms SerreUniformityBridge.alpoge_nonCM_of_fc
#print axioms SerreUniformityBridge.E37_j_notMem
