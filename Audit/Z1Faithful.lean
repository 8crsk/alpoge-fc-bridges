import Mathlib

/-! Verbatim copies of Alpöge's ZilberPinkHeights.lean and ZilberPinkConjecture.lean
    (only the `import Mathlib` lines and the sorry'd `theorem statement` lines removed). -/

section ZPHCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ZilberPinkHeights

namespace PureShimura

open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice n)

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = complexDimension L J₀

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧ arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B → ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) - (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

end PureShimura

namespace OptimalSubvarieties

open Matrix Complex

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)

def defect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) - (krullDimension X 𝓕 W : ℤ)

def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

end

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

end OptimalSubvarieties

namespace MixedShimura

open Matrix Complex PureShimura

variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 → ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2

variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0, (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
    x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1, ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) * (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧ (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = complexDimension D μ₀

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (domain D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)

end MixedShimura

namespace PureShimuraBounds

open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (adjointMatrix L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W → (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)

def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)

def ForAllData (P : ∀ {n : ℕ} (_ : LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure ProjectiveModel (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm L J₀ Γ (k * j) f → ∀ x ∈ cone L J₀ θ (hermitianDomain L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (hermitianDomain L J₀)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀, cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧ cone L J₀ θ (hermitianDomain L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (krullDimension L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def ModelHeights : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura

def AnyModelBounds : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ → ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
    ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

namespace MixedShimuraBounds

open Matrix PureShimura MixedShimura

variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Optimal (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) V W

end MixedShimuraBounds

namespace MixedShimuraBounds.Models

open Matrix PureShimura MixedShimura MvPolynomial

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ i, HeightAtMost R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone θ (MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀, cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧ cone θ (MixedShimura.hermitianDomain D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgebraicOfSize b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
    S = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
    CutOutOverIntegers D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.domain D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → MixedShimura.Arithmetic D μ₀ Γ → ∀ V b, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
  CutOutOverIntegers D μ₀ θ b V → {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ MixedShimura.periodPoints D → Small D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), Index D μ₀ Λ (ackermannBound s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ Model D μ₀ Λ θ (ackermannBound s) ∧
      Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end MixedShimuraBounds.Models

def Statement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights


end ZilberPinkHeights

end
end ZPHCopy

section ZPCCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ZilberPinkConjecture

namespace PureShimura

open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice n)

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = complexDimension L J₀

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧ arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B → ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) - (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Special L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension L J₀ Γ V + krullDimension L J₀ Γ T < krullDimension L J₀ Γ W + krullDimension L J₀ Γ S

def AtypFinite : Prop :=
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧ ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def WellDefined : Prop :=
  (∀ J ∈ hermitianDomain L J₀, Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
  (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
  IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      WellDefined L J₀ Γ ∧ (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ

end PureShimura

namespace OptimalSubvarieties

open Matrix Complex

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)

def defect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) - (krullDimension X 𝓕 W : ℤ)

def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'

def Atypical (S V W : Set A) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension X 𝓕 V + krullDimension X 𝓕 T < krullDimension X 𝓕 W + krullDimension X 𝓕 S

def OptFinite : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 SpecialSet V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, SpecialSet S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 SpecialSet S V Q) ∧ ∀ W, Atypical X 𝓕 SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧ (∀ W, Closed X 𝓕 W → hull R W = W) ∧
    (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 SpecialSet ∧ AtypFinite X 𝓕 SpecialSet

end

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

end OptimalSubvarieties

namespace MixedShimura

open Matrix Complex PureShimura

variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 → ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2

variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0, (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
    x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1, ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) * (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧ (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = complexDimension D μ₀

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (domain D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)

def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints D → Arithmetic D μ₀ Γ →
    OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ) (Special D μ₀ Γ) (OrbitEquivalent D Γ) (complexDimension D μ₀ - Module.finrank ℚ D.u)

end MixedShimura

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, Closed L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight L J₀ Γ δ V →
  {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Comp L J₀ Γ W Z

def EffectiveBound : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s → OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)

end PureShimuraBounds

namespace MixedShimuraBounds

open Matrix PureShimura MixedShimura

variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, HeightAtMost δ χ ∧ MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Optimal (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) V W

def Comp (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Y ∧ Y ⊆ Z) W

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V → (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
  ∀ δ, CutOutInWeight D μ₀ Γ δ V → {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, OptimalWithin D μ₀ Γ V W → ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z

def EffectiveBound : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura.periodPoints D → Small D s → Index D μ₀ Γ s → OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

end MixedShimuraBounds

def Statement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound


end ZilberPinkConjecture

end
end ZPCCopy

/-! ## Z1 audit lemmas (ours). Std axioms only. -/

namespace Z1

/-! ### A. The two Nat junk conventions -/

theorem nat_sSup_unbounded (s : Set ℕ) (h : ¬ BddAbove s) : sSup s = 0 := Nat.sSup_of_not_bddAbove h

theorem nat_sInf_empty : sInf (∅ : Set ℕ) = 0 := Nat.sInf_empty

/-- `defect` subtracts in `ℤ` (both summands are cast first); no truncated Nat subtraction. -/
theorem defect_unfold {n : ℕ} (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.defect L J₀ Γ W =
      ((sInf {m | ∃ S, ZilberPinkHeights.PureShimura.Special L J₀ Γ S ∧ W ⊆ S ∧
          ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ S = m} : ℕ) : ℤ) -
        ((ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ W : ℕ) : ℤ) := rfl

/-! ### B. Rational span of everything is everything -/

theorem spanOver_top (K : Type) [Field K] [CharZero K] (n : ℕ) :
    ZilberPinkHeights.OptimalSubvarieties.spanOver K
      (((⊤ : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℚ))) = ⊤ := by
  rw [eq_top_iff]
  rintro J -
  rw [pi_eq_sum_univ J]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun j => if i = j then 1 else 0, by simp, ?_⟩)
  ext j
  by_cases h : i = j <;> simp [h]

/-! ### C. Generic (OptimalSubvarieties) facts -/

section Generic
open ZilberPinkHeights.OptimalSubvarieties
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

theorem g_subvariety_subset {W : Set A} (h : Subvariety X 𝓕 W) : W ⊆ X := by
  obtain ⟨⟨T, -, rfl⟩, -, -⟩ := h
  exact fun p hp => hp.1

theorem g_chains_mono {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : chains X 𝓕 W₁ ⊆ chains X 𝓕 W₂ := by
  rintro m ⟨c, hc, hci⟩
  exact ⟨c, hc, fun i => ⟨(hci i).1, (hci i).2.trans h⟩⟩

theorem g_chains_subset (W : Set A) : chains X 𝓕 W ⊆ chains X 𝓕 X := by
  rintro m ⟨c, hc, hci⟩
  exact ⟨c, hc, fun i => ⟨(hci i).1, g_subvariety_subset X 𝓕 (hci i).1⟩⟩

theorem fin_one_strictMono {α : Type} [Preorder α] (c : Fin (0 + 1) → α) : StrictMono c :=
  fun i j hij => by
    exfalso
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : (i : ℕ) < j := hij
    omega

theorem g_zero_mem_chains {W : Set A} (h : Subvariety X 𝓕 W) : 0 ∈ chains X 𝓕 W :=
  ⟨fun _ => W, fin_one_strictMono _, fun _ => ⟨h, le_rfl⟩⟩

/-- If the top chain set is bounded, `krullDimension` is never junk: on every subvariety it is
the attained maximum chain length. -/
theorem g_krull_attained (hB : BddAbove (chains X 𝓕 X)) {W : Set A} (hW : Subvariety X 𝓕 W) :
    IsGreatest (chains X 𝓕 W) (krullDimension X 𝓕 W) :=
  ⟨Nat.sSup_mem ⟨0, g_zero_mem_chains X 𝓕 hW⟩ (hB.mono (g_chains_subset X 𝓕 W)),
    fun _ hm => le_csSup (hB.mono (g_chains_subset X 𝓕 W)) hm⟩

/-- With bounded chains and a least special cover `S₀`, the generic `defect W` is literally
`dim S₀ - dim W`. -/
theorem g_defect_eq_least (hB : BddAbove (chains X 𝓕 X))
    {W S₀ : Set A} (hS₀ : IsLeast {S | SpecialSet S ∧ W ⊆ S} S₀) :
    defect X 𝓕 SpecialSet W = (krullDimension X 𝓕 S₀ : ℤ) - (krullDimension X 𝓕 W : ℤ) := by
  have hmem : krullDimension X 𝓕 S₀ ∈
      {m | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = m} := ⟨S₀, hS₀.1.1, hS₀.1.2, rfl⟩
  have hInf : sInf {m | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = m} =
      krullDimension X 𝓕 S₀ := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro _ ⟨S, hS, hWS, rfl⟩
    exact csSup_le_csSup' (hB.mono (g_chains_subset X 𝓕 S)) (g_chains_mono X 𝓕 (hS₀.2 ⟨hS, hWS⟩))
  simp only [defect, hInf]

end Generic

/-! ### D. Pure Shimura (ZilberPinkHeights copy): unconditional facts -/

section Pure
open ZilberPinkHeights.PureShimura
variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem domain_top : domain L J₀ ⊤ = hermitianDomain L J₀ := by
  have h := spanOver_top ℝ n
  unfold ZilberPinkHeights.OptimalSubvarieties.spanOver at h
  ext J
  constructor
  · exact fun h' => h'.1
  · intro hJ
    have hm : J ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) := Submodule.mem_top
    rw [← h] at hm
    exact And.intro hJ hm

theorem subvariety_subset {W : Set (Fin n → ℝ)} (h : Subvariety L J₀ Γ W) :
    W ⊆ hermitianDomain L J₀ := by
  obtain ⟨⟨T, -, rfl⟩, -, -⟩ := h
  exact fun p hp => hp.1

theorem chains_mono {W₁ W₂ : Set (Fin n → ℝ)} (h : W₁ ⊆ W₂) :
    chains L J₀ Γ W₁ ⊆ chains L J₀ Γ W₂ := by
  rintro m ⟨c, hc, hci⟩
  exact ⟨c, hc, fun i => ⟨(hci i).1, (hci i).2.trans h⟩⟩

theorem chains_subset (W : Set (Fin n → ℝ)) :
    chains L J₀ Γ W ⊆ chains L J₀ Γ (hermitianDomain L J₀) := by
  rintro m ⟨c, hc, hci⟩
  exact ⟨c, hc, fun i => ⟨(hci i).1, subvariety_subset L J₀ Γ (hci i).1⟩⟩

theorem zero_mem_chains {W : Set (Fin n → ℝ)} (h : Subvariety L J₀ Γ W) : 0 ∈ chains L J₀ Γ W :=
  ⟨fun _ => W, fin_one_strictMono _, fun _ => ⟨h, le_rfl⟩⟩

/-- **The `sInf ∅` junk in pure `defect` is unreachable**, unconditionally: for
`J₀ ∈ periodPoints`, the `U = ⊤` special set contains the whole Hermitian domain, so every
`W ⊆ hermitianDomain` (in particular every closed set / subvariety) has a special cover.
No hypothesis on `Γ`. -/
theorem special_cover_nonempty (hJ₀ : J₀ ∈ periodPoints L) (W : Set (Fin n → ℝ))
    (hW : W ⊆ hermitianDomain L J₀) : ∃ S, Special L J₀ Γ S ∧ W ⊆ S := by
  refine ⟨_, ⟨⊤, fun _ _ _ _ => Submodule.mem_top,
    ⟨J₀, by rw [domain_top]; exact mem_connectedComponentIn hJ₀⟩, rfl⟩, fun J hJ =>
      ⟨1, Γ.one_mem, J, by rw [domain_top]; exact hW hJ, ?_⟩⟩
  simp [arithmeticAction]

theorem defect_inf_attained (hJ₀ : J₀ ∈ periodPoints L) {W : Set (Fin n → ℝ)}
    (hW : W ⊆ hermitianDomain L J₀) :
    IsLeast {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m}
      (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m}) := by
  obtain ⟨S, hS, hWS⟩ := special_cover_nonempty L J₀ Γ hJ₀ W hW
  exact ⟨Nat.sInf_mem ⟨_, S, hS, hWS, rfl⟩, fun _ hm => Nat.sInf_le hm⟩

theorem krull_attained (hB : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {W : Set (Fin n → ℝ)} (hW : Subvariety L J₀ Γ W) :
    IsGreatest (chains L J₀ Γ W) (krullDimension L J₀ Γ W) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_chains L J₀ Γ hW⟩ (hB.mono (chains_subset L J₀ Γ W)),
    fun _ hm => le_csSup (hB.mono (chains_subset L J₀ Γ W)) hm⟩

theorem krull_mono (hB : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {W₁ W₂ : Set (Fin n → ℝ)} (h : W₁ ⊆ W₂) :
    krullDimension L J₀ Γ W₁ ≤ krullDimension L J₀ Γ W₂ :=
  csSup_le_csSup' (hB.mono (chains_subset L J₀ Γ W₂)) (chains_mono L J₀ Γ h)

/-- With bounded chains and a least special cover `S₀`, `defect W` is literally
`dim S₀ - dim W`. -/
theorem defect_eq_least (hB : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {W S₀ : Set (Fin n → ℝ)} (hS₀ : IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S₀) :
    defect L J₀ Γ W = (krullDimension L J₀ Γ S₀ : ℤ) - (krullDimension L J₀ Γ W : ℤ) := by
  have hmem : krullDimension L J₀ Γ S₀ ∈
      {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} :=
    ⟨S₀, hS₀.1.1, hS₀.1.2, rfl⟩
  have hInf : sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} =
      krullDimension L J₀ Γ S₀ := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro _ ⟨S, hS, hWS, rfl⟩
    exact krull_mono L J₀ Γ hB (hS₀.2 ⟨hS, hWS⟩)
  simp only [defect, hInf]

end Pure

/-- `ForAllData` has no admissible level when `s < 3` (the `3 ∣ M`, `M ≤ s` scope). -/
theorem no_level_below_three (s M : ℕ) (hs : s < 3) (hM : 0 < M) (h3 : 3 ∣ M) (hMs : M ≤ s) :
    False := by
  obtain ⟨k, rfl⟩ := h3
  omega

/-! ### E. Mixed Shimura (ZilberPinkHeights copy): special cover always exists -/

section Mixed
open ZilberPinkHeights.PureShimura ZilberPinkHeights.MixedShimura
variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem mixed_domain_top :
    ZilberPinkHeights.MixedShimura.domain D μ₀ ⊤ =
      ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ := by
  ext μ
  constructor
  · exact fun h => h.1
  · intro hμ
    have hm : μ ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := Submodule.mem_top
    rw [← spanOver_top ℂ n] at hm
    exact And.intro hμ hm

/-- **The `sInf ∅` junk in mixed `defect` is unreachable**, unconditionally (`U = ⊤`). -/
theorem mixed_special_cover_nonempty (hμ₀ : μ₀ ∈ ZilberPinkHeights.MixedShimura.periodPoints D)
    (W : Set (Fin n → ℂ)) (hW : W ⊆ ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀) :
    ∃ S, ZilberPinkHeights.MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S := by
  refine ⟨_, ⟨⊤, fun _ _ _ _ => Submodule.mem_top, le_top,
    ⟨μ₀, by rw [mixed_domain_top]; exact mem_connectedComponentIn hμ₀⟩, rfl⟩, fun μ hμ =>
      ⟨μ, by rw [mixed_domain_top]; exact hW hμ, 1, Γ.one_mem, 0, Submodule.zero_mem _, ?_⟩⟩
  simp [adjointMatrix]

end Mixed

/-! ### F. Translating ZilberPinkHeights data to ZilberPinkConjecture data.
The two files declare *distinct* structures `LieLattice`, `Datum`, `IsForm` with identical
fields, so `Closed`/`forms` are only propositionally (not definitionally) equal across files. -/

def toZPC {n : ℕ} (L : ZilberPinkHeights.PureShimura.LieLattice n) :
    ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩

def toZPCDatum {n : ℕ} (D : ZilberPinkHeights.MixedShimura.Datum n) :
    ZilberPinkConjecture.MixedShimura.Datum n :=
  ⟨toZPC D.L, D.w, D.u, D.deg, D.cen, D.low⟩

section Transfer
variable {n : ℕ} (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
  (Γ : Subgroup (GL (Fin n) ℤ))

theorem isForm_iff (k : ℕ) (f : ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ) :
    ZilberPinkHeights.PureShimura.IsForm L J₀ Γ k f ↔
      ZilberPinkConjecture.PureShimura.IsForm (toZPC L) J₀ Γ k f :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem closed_iff (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Closed L J₀ Γ W ↔
      ZilberPinkConjecture.PureShimura.Closed (toZPC L) J₀ Γ W := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, fun f hf => (hT f hf).imp fun k => (isForm_iff L J₀ Γ k f).1, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, fun f hf => (hT f hf).imp fun k => (isForm_iff L J₀ Γ k f).2, rfl⟩

theorem subvariety_iff (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ W ↔
      ZilberPinkConjecture.PureShimura.Subvariety (toZPC L) J₀ Γ W := by
  unfold ZilberPinkHeights.PureShimura.Subvariety ZilberPinkConjecture.PureShimura.Subvariety
  simp only [closed_iff]

theorem chains_eq (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.chains L J₀ Γ W =
      ZilberPinkConjecture.PureShimura.chains (toZPC L) J₀ Γ W := by
  unfold ZilberPinkHeights.PureShimura.chains ZilberPinkConjecture.PureShimura.chains
  simp only [subvariety_iff]

theorem krull_eq (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ W =
      ZilberPinkConjecture.PureShimura.krullDimension (toZPC L) J₀ Γ W := by
  unfold ZilberPinkHeights.PureShimura.krullDimension
    ZilberPinkConjecture.PureShimura.krullDimension
  rw [chains_eq]

theorem special_iff (S : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Special L J₀ Γ S ↔
      ZilberPinkConjecture.PureShimura.Special (toZPC L) J₀ Γ S := Iff.rfl

theorem defect_eq (W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.defect L J₀ Γ W =
      ZilberPinkConjecture.PureShimura.defect (toZPC L) J₀ Γ W := by
  unfold ZilberPinkHeights.PureShimura.defect ZilberPinkConjecture.PureShimura.defect
  simp only [krull_eq, special_iff]

/-- The pure `Optimal` of the two files is the same predicate (propositionally). -/
theorem optimal_iff (V W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Optimal L J₀ Γ V W ↔
      ZilberPinkConjecture.PureShimura.Optimal (toZPC L) J₀ Γ V W := by
  unfold ZilberPinkHeights.PureShimura.Optimal ZilberPinkConjecture.PureShimura.Optimal
  simp only [subvariety_iff, defect_eq]

theorem index_arith (s : ℕ) (h : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ s) :
    ZilberPinkConjecture.PureShimura.Arithmetic (toZPC L) J₀ Γ := by
  obtain ⟨h1, T, -, hT⟩ := h
  exact ⟨h1, (T : Set _), T.finite_toSet, fun γ hγ =>
    let ⟨t, ht, h⟩ := hT γ hγ; ⟨t, ht, h⟩⟩

end Transfer

section TransferMixed
variable {n : ℕ} (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
  (Γ : Subgroup (GL (Fin n) ℤ))

theorem isFormM_iff (k : ℕ) (χ : Fin n → ℚ)
    (f : ZilberPinkHeights.MixedShimura.FrameMatrix D μ₀ → ℂ) :
    ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ k χ f ↔
      ZilberPinkConjecture.MixedShimura.IsForm (toZPCDatum D) μ₀ Γ k χ f :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem forms_eq :
    ZilberPinkHeights.MixedShimura.forms D μ₀ Γ =
      ZilberPinkConjecture.MixedShimura.forms (toZPCDatum D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms ZilberPinkConjecture.MixedShimura.forms
  simp only [isFormM_iff]
  rfl

end TransferMixed

/-! ### G. Main: ZilberPinkConjecture.Statement makes ZilberPinkHeights' junk unreachable,
and the defect is the textbook one. -/

/-- **Pure.** For every datum in the scope of `ModelHeights` / `AnyModelBounds`
(`J₀ ∈ periodPoints`, `Index L J₀ Γ s`), assuming the separately proved
`ZilberPinkConjecture.Statement`: the chain set of the Hermitian domain is bounded with
maximum `complexDimension`; every special set is a subvariety with attained dimension; every
subvariety `W` has attained dimension and a least special cover `S₀`, and
`defect W = dim S₀ - dim W`. Hence neither Nat junk convention ever fires in `Optimal`,
`Comp`, `FewOptimal`, `OptimalHeights`. -/
theorem zpc_no_junk_pure (hZPC : ZilberPinkConjecture.Statement) {n : ℕ}
    (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ)
    (hJ₀ : J₀ ∈ ZilberPinkHeights.PureShimura.periodPoints L)
    (hΓ : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ s) :
    IsGreatest (ZilberPinkHeights.PureShimura.chains L J₀ Γ
        (ZilberPinkHeights.PureShimura.hermitianDomain L J₀))
      (ZilberPinkHeights.PureShimura.complexDimension L J₀) ∧
    (∀ S, ZilberPinkHeights.PureShimura.Special L J₀ Γ S →
      ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ S ∧
      IsGreatest (ZilberPinkHeights.PureShimura.chains L J₀ Γ S)
        (ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ S)) ∧
    ∀ W, ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ W →
      IsGreatest (ZilberPinkHeights.PureShimura.chains L J₀ Γ W)
          (ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ W) ∧
      ∃ S₀, IsLeast {S | ZilberPinkHeights.PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S₀ ∧
        ZilberPinkHeights.PureShimura.defect L J₀ Γ W =
          (ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ S₀ : ℤ) -
            (ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ W : ℤ) := by
  obtain ⟨⟨-, hSp, hG, hLeast⟩, -, -⟩ :=
    hZPC.1 n (toZPC L) J₀ Γ hJ₀ (index_arith L J₀ Γ s hΓ)
  rw [← chains_eq] at hG
  have hG' : IsGreatest (ZilberPinkHeights.PureShimura.chains L J₀ Γ
      (ZilberPinkHeights.PureShimura.hermitianDomain L J₀))
      (ZilberPinkHeights.PureShimura.complexDimension L J₀) := hG
  have hB := (⟨_, hG'.2⟩ : BddAbove _)
  have hSp' : ∀ S, ZilberPinkHeights.PureShimura.Special L J₀ Γ S →
      ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ S := fun S hS =>
    (subvariety_iff L J₀ Γ S).2 (hSp S ((special_iff L J₀ Γ S).1 hS))
  refine ⟨hG', fun S hS => ⟨hSp' S hS, krull_attained L J₀ Γ hB (hSp' S hS)⟩,
    fun W hW => ⟨krull_attained L J₀ Γ hB hW, ?_⟩⟩
  obtain ⟨S₀, hS₀⟩ := hLeast W ((subvariety_iff L J₀ Γ W).1 hW)
  have hS₀' : IsLeast {S | ZilberPinkHeights.PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S₀ := hS₀
  exact ⟨S₀, hS₀', defect_eq_least L J₀ Γ hB hS₀'⟩

/-- **Mixed.** Same for the mixed `OptimalWithin` used in `Models.HeightsAtMost`
(`μ₀ ∈ periodPoints`, `Arithmetic D μ₀ Γ`), via `ZilberPinkHolds`. -/
theorem zpc_no_junk_mixed (hZPC : ZilberPinkConjecture.Statement) {n : ℕ}
    (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hμ₀ : μ₀ ∈ ZilberPinkHeights.MixedShimura.periodPoints D)
    (hΓ : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ) :
    BddAbove (ZilberPinkHeights.OptimalSubvarieties.chains
        (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
        (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ)
        (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)) ∧
    (∀ S, ZilberPinkHeights.MixedShimura.Special D μ₀ Γ S →
      ZilberPinkHeights.OptimalSubvarieties.Subvariety
        (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
        (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) S ∧
      IsGreatest (ZilberPinkHeights.OptimalSubvarieties.chains
          (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) S)
        (ZilberPinkHeights.OptimalSubvarieties.krullDimension
          (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) S)) ∧
    ∀ W, ZilberPinkHeights.OptimalSubvarieties.Subvariety
        (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
        (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) W →
      IsGreatest (ZilberPinkHeights.OptimalSubvarieties.chains
          (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) W)
        (ZilberPinkHeights.OptimalSubvarieties.krullDimension
          (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) W) ∧
      ∃ S₀, IsLeast {S | ZilberPinkHeights.MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S} S₀ ∧
        ZilberPinkHeights.OptimalSubvarieties.defect
            (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
            (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ)
            (ZilberPinkHeights.MixedShimura.Special D μ₀ Γ) W =
          (ZilberPinkHeights.OptimalSubvarieties.krullDimension
              (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
              (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) S₀ : ℤ) -
            (ZilberPinkHeights.OptimalSubvarieties.krullDimension
              (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
              (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) W : ℤ) := by
  obtain ⟨⟨-, -, hSp, hG, hLeast⟩, -, -⟩ := hZPC.2.1 n (toZPCDatum D) μ₀ Γ hμ₀ hΓ
  rw [← forms_eq] at hSp hG hLeast
  have hB : BddAbove (ZilberPinkHeights.OptimalSubvarieties.chains
      (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ)
      (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)) := ⟨_, hG.2⟩
  have hSp' : ∀ S, ZilberPinkHeights.MixedShimura.Special D μ₀ Γ S →
      ZilberPinkHeights.OptimalSubvarieties.Subvariety
        (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
        (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) S := hSp
  refine ⟨hB, fun S hS => ⟨hSp' S hS, g_krull_attained _ _ hB (hSp' S hS)⟩,
    fun W hW => ⟨g_krull_attained _ _ hB hW, ?_⟩⟩
  obtain ⟨S₀, hS₀⟩ := hLeast W hW
  have hS₀' : IsLeast {S | ZilberPinkHeights.MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S} S₀ := hS₀
  exact ⟨S₀, hS₀', g_defect_eq_least _ _ _ hB hS₀'⟩

/-! ### H. ZilberPinkHeights is not weak: it implies ZPC's pure finiteness conjunct verbatim -/

/-- `ModelHeights` alone yields, for every pure datum with arithmetic `Γ`, finiteness of the
optimal subvarieties of every subvariety `V`: exactly the second conjunct of
`ZilberPinkConjecture.PureShimura.ZilberPink` (same `Optimal`, via `optimal_iff`). -/
theorem modelHeights_optFinite (h : ZilberPinkHeights.PureShimuraBounds.ModelHeights) {n : ℕ}
    (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ ZilberPinkHeights.PureShimura.periodPoints L)
    (hΓ : ZilberPinkConjecture.PureShimura.Arithmetic (toZPC L) J₀ Γ) :
    ∀ V, ZilberPinkConjecture.PureShimura.Subvariety (toZPC L) J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal (toZPC L) J₀ Γ V W}.Finite := by
  obtain ⟨h1, T, hT, hT2⟩ := hΓ
  obtain ⟨s, hs3, hsT, hsc⟩ : ∃ s : ℕ, n + 3 ≤ s ∧ hT.toFinset.card ≤ s ∧
      ∀ i j k, (L.c i j k).natAbs ≤ s :=
    ⟨n + hT.toFinset.card + 3 + ∑ i, ∑ j, ∑ k, (L.c i j k).natAbs, by omega, by omega,
      fun i j k => by
        have hle : (L.c i j k).natAbs ≤ ∑ i, ∑ j, ∑ k, (L.c i j k).natAbs :=
          (Finset.single_le_sum (f := fun k => (L.c i j k).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ k)).trans
          ((Finset.single_le_sum (f := fun j => ∑ k, (L.c i j k).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, (L.c i j k).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
        omega⟩
  have hSmall : ZilberPinkHeights.PureShimuraBounds.Small L s := by
    refine ⟨by omega, fun i j k => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hsc i j k
  have hIndex : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ s :=
    ⟨h1, hT.toFinset, hsT, fun γ hγ =>
      let ⟨t, ht, h⟩ := hT2 γ hγ; ⟨t, hT.mem_toFinset.2 ht, h⟩⟩
  obtain ⟨r, θ, ζ, -, hMB, -⟩ :=
    h n L J₀ 3 s hJ₀ hSmall (by norm_num) (dvd_refl 3) (by omega) Γ hIndex
  intro V hV
  have hV' := (subvariety_iff L J₀ Γ V).2 hV
  obtain ⟨⟨δ, D, K, hD, hζ, hcut⟩, hfew⟩ := hMB V hV'.1
  have hfin := (hfew δ D 1 K one_pos hD hζ hcut).1
  have e : {W | ZilberPinkHeights.PureShimura.Optimal L J₀ Γ V W} =
      {W | ZilberPinkConjecture.PureShimura.Optimal (toZPC L) J₀ Γ V W} :=
    Set.ext fun W => optimal_iff L J₀ Γ V W
  rw [← e]
  exact hfin

theorem statement_optFinite (h : ZilberPinkHeights.Statement) {n : ℕ}
    (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ ZilberPinkHeights.PureShimura.periodPoints L)
    (hΓ : ZilberPinkConjecture.PureShimura.Arithmetic (toZPC L) J₀ Γ) :
    ∀ V, ZilberPinkConjecture.PureShimura.Subvariety (toZPC L) J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal (toZPC L) J₀ Γ V W}.Finite :=
  modelHeights_optFinite h.1 L J₀ Γ hJ₀ hΓ

end Z1

#print axioms Z1.defect_unfold
#print axioms Z1.spanOver_top
#print axioms Z1.special_cover_nonempty
#print axioms Z1.defect_inf_attained
#print axioms Z1.mixed_special_cover_nonempty
#print axioms Z1.no_level_below_three
#print axioms Z1.g_defect_eq_least
#print axioms Z1.defect_eq_least
#print axioms Z1.optimal_iff
#print axioms Z1.forms_eq
#print axioms Z1.zpc_no_junk_pure
#print axioms Z1.zpc_no_junk_mixed
#print axioms Z1.modelHeights_optFinite
#print axioms Z1.statement_optFinite
