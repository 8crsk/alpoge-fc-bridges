import Mathlib

namespace W2CMAudit

def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

def WithoutComplexMultiplication {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def RationalCMLatticeJClassification : Prop :=
  ∀ (L : PeriodPair) (q : ℚ),
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 →
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (q : ℂ) →
    (∃ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) ∧ ∀ n : ℤ, α ≠ n) →
    q ∈ cmJInvariants

open scoped Real

/-- Period pair `(z, 1)` associated to `z : UpperHalfPlane`. -/
noncomputable def ofUpperHalfPlane (z : UpperHalfPlane) : PeriodPair where
  ω₁ := (z : ℂ)
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him : (a • (z : ℂ) + b • (1 : ℂ)).im = 0 := by rw [hab, Complex.zero_im]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, add_zero, zero_mul] at him
    have ha : a = 0 := (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
    subst ha
    have hb : (b : ℂ) = 0 := by simpa using hab
    exact ⟨rfl, Complex.ofReal_eq_zero.mp hb⟩

/-- Scale a `PeriodPair` by `c ≠ 0`. -/
noncomputable def scalePeriodPair (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h2 : c * (a • L.ω₁ + b • L.ω₂) = 0 := by
      simpa [Complex.real_smul, mul_add, mul_left_comm, mul_assoc] using hab
    exact LinearIndependent.pair_iff.mp L.indep a b ((mul_eq_zero.mp h2).resolve_left hc)

/-- Negate the first period of a `PeriodPair` (preserving the lattice). -/
noncomputable def flipFirst (L : PeriodPair) : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h2 : (-a) • L.ω₁ + b • L.ω₂ = 0 := by
      simpa [Complex.real_smul, neg_mul, mul_neg] using hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp L.indep (-a) b h2
    exact ⟨neg_eq_zero.mp ha, hb⟩

lemma flipFirst_lattice (L : PeriodPair) : (flipFirst L).lattice = L.lattice := by
  ext x
  simp only [PeriodPair.mem_lattice, flipFirst]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

lemma flipFirst_G (L : PeriodPair) (n : ℕ) : (flipFirst L).G n = L.G n := by
  let e : (flipFirst L).lattice ≃ L.lattice :=
    { toFun := fun l => ⟨l.1, flipFirst_lattice L ▸ l.2⟩
      invFun := fun l => ⟨l.1, (flipFirst_lattice L).symm ▸ l.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq]
  rfl

lemma flipFirst_g₂ (L : PeriodPair) : (flipFirst L).g₂ = L.g₂ := by
  simp [PeriodPair.g₂, flipFirst_G]

lemma flipFirst_g₃ (L : PeriodPair) : (flipFirst L).g₃ = L.g₃ := by
  simp [PeriodPair.g₃, flipFirst_G]

lemma mem_scalePeriodPair_lattice (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω : ℂ) :
    ω ∈ (scalePeriodPair L c hc).lattice ↔ c⁻¹ * ω ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scalePeriodPair]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m, n, ?_⟩
    field_simp [hc]
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have h' : c * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = c * (c⁻¹ * ω) := congrArg (c * ·) h
    rw [mul_inv_cancel_left₀ hc] at h'
    linear_combination h'

noncomputable def scaleLatticeEquiv (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    L.lattice ≃ (scalePeriodPair L c hc).lattice where
  toFun l := ⟨c * l.1, (mem_scalePeriodPair_lattice L c hc (c * l.1)).mpr
    (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l.1, (mem_scalePeriodPair_lattice L c hc l.1).mp l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc l.1)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc l.1)

lemma scalePeriodPair_G (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    (scalePeriodPair L c hc).G n = c⁻¹ ^ n * L.G n := by
  rw [PeriodPair.G, ← (scaleLatticeEquiv L c hc).tsum_eq, PeriodPair.G, ← tsum_mul_left]
  congr with l
  simp only [scaleLatticeEquiv, Equiv.coe_fn_mk, mul_pow, mul_inv_rev]
  ring

lemma scalePeriodPair_g₂ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₂ = c⁻¹ ^ 4 * L.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, scalePeriodPair_G]
  ring

lemma scalePeriodPair_g₃ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₃ = c⁻¹ ^ 6 * L.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, scalePeriodPair_G]
  ring

lemma ofUpperHalfPlane_G_eq (z : UpperHalfPlane) {k : ℕ} (hk : 3 ≤ k) :
    (ofUpperHalfPlane z).G k =
      riemannZeta k * (2 * ModularForm.E hk z) := by
  let L := ofUpperHalfPlane z
  have htsum : L.G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v z := by
    rw [PeriodPair.G, ← L.latticeBasis.equivFun.symm.toEquiv.tsum_eq]
    congr with v
    have hv : ((L.latticeBasis.equivFun.symm v : L.lattice) : ℂ) =
        (v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ) := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, AddMemClass.coe_add,
        SetLike.val_smul, SetLike.val_smul, zsmul_eq_mul, zsmul_eq_mul,
        PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one]
      simp [L, ofUpperHalfPlane]
    rw [LinearEquiv.coe_toEquiv, hv, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  rw [htsum, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
  have hE : (ModularForm.E hk z : ℂ) = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k z := rfl
  rw [hE]
  ring

lemma riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  norm_num [hb, Nat.factorial] at h
  convert h using 1
  ring

lemma ofUpperHalfPlane_g₂ (z : UpperHalfPlane) :
    (ofUpperHalfPlane z).g₂ = (4 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 * ModularForm.E₄ z := by
  rw [PeriodPair.g₂, ofUpperHalfPlane_G_eq z (by norm_num : 3 ≤ 4)]
  norm_num
  rw [riemannZeta_four]
  ring

lemma ofUpperHalfPlane_g₃ (z : UpperHalfPlane) :
    (ofUpperHalfPlane z).g₃ = (8 / 27 : ℂ) * (Real.pi : ℂ) ^ 6 * ModularForm.E₆ z := by
  rw [PeriodPair.g₃, ofUpperHalfPlane_G_eq z (by norm_num : 3 ≤ 6)]
  norm_num
  rw [riemannZeta_six]
  ring

lemma ofUpperHalfPlane_disc (z : UpperHalfPlane) :
    (ofUpperHalfPlane z).g₂ ^ 3 - 27 * (ofUpperHalfPlane z).g₃ ^ 2 =
      (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant z := by
  rw [ofUpperHalfPlane_g₂, ofUpperHalfPlane_g₃, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma ofUpperHalfPlane_disc_ne_zero (z : UpperHalfPlane) :
    (ofUpperHalfPlane z).g₂ ^ 3 - 27 * (ofUpperHalfPlane z).g₃ ^ 2 ≠ 0 := by
  rw [ofUpperHalfPlane_disc]
  refine mul_ne_zero (pow_ne_zero 12 (mul_ne_zero two_ne_zero ?_)) (ModularForm.discriminant_ne_zero z)
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

lemma ofUpperHalfPlane_j (z : UpperHalfPlane) :
    1728 * (ofUpperHalfPlane z).g₂ ^ 3 /
      ((ofUpperHalfPlane z).g₂ ^ 3 - 27 * (ofUpperHalfPlane z).g₃ ^ 2) =
      ModularForm.E₄ z ^ 3 / ModularForm.discriminant z := by
  have hpi : (2 * (Real.pi : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero 12 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [ofUpperHalfPlane_disc, ofUpperHalfPlane_g₂]
  have h64 : (1728 : ℂ) * ((4 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 * ModularForm.E₄ z) ^ 3 =
      (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.E₄ z ^ 3 := by ring
  rw [h64, mul_div_mul_left _ _ hpi]

lemma periodPair_ω₂_ne_zero (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.mp L.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

lemma periodPair_ratio_im_ne_zero (L : PeriodPair) : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro him
  have hω₂ := periodPair_ω₂_ne_zero L
  have hre : ((L.ω₁ / L.ω₂).re : ℂ) = L.ω₁ / L.ω₂ := by
    apply Complex.ext <;> simp [him]
  have hrel : (1 : ℝ) • L.ω₁ + (-(L.ω₁ / L.ω₂).re) • L.ω₂ = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_one, one_mul, Complex.ofReal_neg, hre]
    field_simp [hω₂]
    ring
  exact one_ne_zero (LinearIndependent.pair_iff.mp L.indep 1 (-(L.ω₁ / L.ω₂).re) hrel).1

lemma exists_upperHalfPlane_of_periodPair (L : PeriodPair) :
    ∃ (L' : PeriodPair), 0 < (L'.ω₁ / L'.ω₂).im ∧
      L'.lattice = L.lattice ∧ L'.g₂ = L.g₂ ∧ L'.g₃ = L.g₃ := by
  rcases lt_or_gt_of_ne (periodPair_ratio_im_ne_zero L) with hneg | hpos
  · refine ⟨flipFirst L, ?_, flipFirst_lattice L, flipFirst_g₂ L, flipFirst_g₃ L⟩
    dsimp [flipFirst]
    rw [neg_div, Complex.neg_im, neg_pos]
    exact hneg
  · exact ⟨L, hpos, rfl, rfl, rfl⟩

/-- Every `PeriodPair` has non-vanishing discriminant `g₂³ - 27 g₃² ≠ 0`. -/
theorem periodPair_disc_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hpos, _, hg₂, hg₃⟩ := exists_upperHalfPlane_of_periodPair L
  rw [← hg₂, ← hg₃]
  let τ : UpperHalfPlane := ⟨L'.ω₁ / L'.ω₂, hpos⟩
  have hω₂ := periodPair_ω₂_ne_zero L'
  have hL' : L' = scalePeriodPair (ofUpperHalfPlane τ) L'.ω₂ hω₂ := by
    cases L' with | mk ω₁ ω₂ indep =>
    dsimp [scalePeriodPair, ofUpperHalfPlane, τ] at hω₂ ⊢
    congr 1
    · exact (mul_div_cancel₀ ω₁ hω₂).symm
    · exact (mul_one ω₂).symm
  rw [hL', scalePeriodPair_g₂, scalePeriodPair_g₃]
  have hscale : (L'.ω₂⁻¹ ^ 4 * (ofUpperHalfPlane τ).g₂) ^ 3 -
      27 * (L'.ω₂⁻¹ ^ 6 * (ofUpperHalfPlane τ).g₃) ^ 2 =
      L'.ω₂⁻¹ ^ 12 * ((ofUpperHalfPlane τ).g₂ ^ 3 - 27 * (ofUpperHalfPlane τ).g₃ ^ 2) := by ring
  rw [hscale]
  exact mul_ne_zero (pow_ne_zero 12 (inv_ne_zero hω₂)) (ofUpperHalfPlane_disc_ne_zero τ)

/-- Upper-half-plane formulation of the rational CM `j`-invariant classification:
if `τ ∈ ℍ` satisfies a quadratic equation `A τ² + B τ + C = 0` over `ℤ` (`A ≠ 0`)
and `E₄(τ)³ / Δ(τ) ∈ ℚ`, then that rational number lies in `cmJInvariants`. -/
def RationalCMUpperHalfPlaneJ : Prop :=
  ∀ (τ : UpperHalfPlane) (A B C : ℤ) (q : ℚ),
    A ≠ 0 →
    A * (τ : ℂ) ^ 2 + B * (τ : ℂ) + C = 0 →
    ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ = (q : ℂ) →
    q ∈ cmJInvariants

/-- `RationalCMUpperHalfPlaneJ` implies `RationalCMLatticeJClassification`. -/
theorem rationalCMLattice_of_upperHalfPlaneJ (hUHP : RationalCMUpperHalfPlaneJ) :
    RationalCMLatticeJClassification := by
  intro L q _ hj ⟨α, hα, hnotZ⟩
  obtain ⟨L', hpos, hlat, hg₂, hg₃⟩ := exists_upperHalfPlane_of_periodPair L
  rw [← hg₂, ← hg₃] at hj
  have hα' : ∀ ω ∈ L'.lattice, α * ω ∈ L'.lattice := by simpa [hlat] using hα
  let τ : UpperHalfPlane := ⟨L'.ω₁ / L'.ω₂, hpos⟩
  have hω₂ := periodPair_ω₂_ne_zero L'
  have hL' : L' = scalePeriodPair (ofUpperHalfPlane τ) L'.ω₂ hω₂ := by
    cases L' with | mk ω₁ ω₂ indep =>
    dsimp [scalePeriodPair, ofUpperHalfPlane, τ] at hω₂ ⊢
    congr 1
    · exact (mul_div_cancel₀ ω₁ hω₂).symm
    · exact (mul_one ω₂).symm
  have hj_uhp : ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ = (q : ℂ) := by
    rw [← ofUpperHalfPlane_j τ, ← hj, hL', scalePeriodPair_g₂, scalePeriodPair_g₃]
    have hc : L'.ω₂⁻¹ ^ 12 ≠ 0 := pow_ne_zero 12 (inv_ne_zero hω₂)
    have hnum : 1728 * (L'.ω₂⁻¹ ^ 4 * (ofUpperHalfPlane τ).g₂) ^ 3 =
        L'.ω₂⁻¹ ^ 12 * (1728 * (ofUpperHalfPlane τ).g₂ ^ 3) := by ring
    have hden : (L'.ω₂⁻¹ ^ 4 * (ofUpperHalfPlane τ).g₂) ^ 3 -
        27 * (L'.ω₂⁻¹ ^ 6 * (ofUpperHalfPlane τ).g₃) ^ 2 =
        L'.ω₂⁻¹ ^ 12 * ((ofUpperHalfPlane τ).g₂ ^ 3 - 27 * (ofUpperHalfPlane τ).g₃ ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc]
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hα' L'.ω₁ L'.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hα' L'.ω₂ L'.ω₂_mem_lattice)
  have hω₁ : L'.ω₁ = (τ : ℂ) * L'.ω₂ := (div_mul_cancel₀ L'.ω₁ hω₂).symm
  have hα_eq : α = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
    apply mul_right_cancel₀ hω₂
    calc α * L'.ω₂ = (c : ℂ) * L'.ω₁ + (d : ℂ) * L'.ω₂ := hcd.symm
      _ = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * L'.ω₂ := by rw [hω₁]; ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hnotZ d
    simp [hα_eq, hc0]
  have hquad : (c : ℂ) * (τ : ℂ) ^ 2 + ((d - a : ℤ) : ℂ) * (τ : ℂ) + ((-b : ℤ) : ℂ) = 0 := by
    apply mul_right_cancel₀ hω₂
    rw [zero_mul]
    have hab' : ((a : ℂ) * (τ : ℂ) + (b : ℂ)) * L'.ω₂ =
        ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * (τ : ℂ) * L'.ω₂ := by
      calc ((a : ℂ) * (τ : ℂ) + (b : ℂ)) * L'.ω₂
          = (a : ℂ) * L'.ω₁ + (b : ℂ) * L'.ω₂ := by rw [hω₁]; ring
        _ = α * L'.ω₁ := hab
        _ = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * ((τ : ℂ) * L'.ω₂) := by rw [hα_eq, hω₁]
        _ = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * (τ : ℂ) * L'.ω₂ := by ring
    push_cast
    linear_combination -hab'
  exact hUHP τ c (d - a) (-b) q hc_ne hquad hj_uhp

/-- `WithoutComplexMultiplication` is genuinely FALSE on `ofJ1728 ℚ` (`Y² = X³ + X`, `j = 1728`). -/
theorem not_withoutCM_ofJ1728 :
    ¬ WithoutComplexMultiplication (WeierstrassCurve.ofJ1728 ℚ) := by
  intro hW
  let zI : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let LI := ofUpperHalfPlane zI
  have hImem : ∀ ω ∈ LI.lattice, Complex.I * ω ∈ LI.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    rw [PeriodPair.mem_lattice]
    refine ⟨n, -m, ?_⟩
    simp only [LI, ofUpperHalfPlane, zI, Int.cast_neg]
    linear_combination -(m : ℂ) * Complex.I_sq
  have hImem' : ∀ ω ∈ LI.lattice, (-Complex.I) * ω ∈ LI.lattice := by
    intro ω hω
    simpa [neg_mul] using LI.lattice.neg_mem (hImem ω hω)
  let mulIEquiv : LI.lattice ≃ LI.lattice :=
    { toFun := fun l => ⟨Complex.I * l.1, hImem l.1 l.2⟩
      invFun := fun l => ⟨-Complex.I * l.1, hImem' l.1 l.2⟩
      left_inv := fun l => Subtype.ext (by
        calc -Complex.I * (Complex.I * l.1) = -(Complex.I ^ 2) * l.1 := by ring
          _ = l.1 := by rw [Complex.I_sq]; ring)
      right_inv := fun l => Subtype.ext (by
        calc Complex.I * (-Complex.I * l.1) = -(Complex.I ^ 2) * l.1 := by ring
          _ = l.1 := by rw [Complex.I_sq]; ring) }
  have hG6 : LI.G 6 = 0 := by
    rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← mulIEquiv.tsum_eq]
    congr with l
    have hI6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = -1 := by rw [Complex.I_sq]; norm_num
    rw [show (mulIEquiv l : ℂ) = Complex.I * l.1 from rfl, mul_pow, hI6, neg_one_mul, inv_neg]
  have hg₃ : LI.g₃ = 0 := by simp [PeriodPair.g₃, hG6]
  have hg₂_ne : LI.g₂ ≠ 0 := by
    have hdisc := periodPair_disc_ne_zero LI
    rw [hg₃] at hdisc
    intro h0
    apply hdisc
    simp [h0]
  obtain ⟨c, hc4⟩ := IsAlgClosed.exists_pow_nat_eq (LI.g₂ / (-4 : ℂ)) (by norm_num : 0 < 4)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num)] at hc4
    exact hg₂_ne (div_eq_zero_iff.mp hc4.symm |>.resolve_right (by norm_num))
  let L := scalePeriodPair LI c hc_ne
  have hLg₂ : L.g₂ = ((WeierstrassCurve.ofJ1728 ℚ).map (Rat.castHom ℂ)).c₄ / 12 := by
    rw [WeierstrassCurve.map_c₄, WeierstrassCurve.ofJ1728_c₄]
    dsimp [L]
    rw [scalePeriodPair_g₂, inv_pow, hc4]
    have h1 : (LI.g₂ / (-4 : ℂ))⁻¹ * LI.g₂ = -4 := by
      field_simp [hg₂_ne]
    rw [h1]
    norm_num
  have hLg₃ : L.g₃ = ((WeierstrassCurve.ofJ1728 ℚ).map (Rat.castHom ℂ)).c₆ / 216 := by
    have hc6_0 : (WeierstrassCurve.ofJ1728 ℚ).c₆ = 0 := by
      simp [WeierstrassCurve.ofJ1728, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    rw [WeierstrassCurve.map_c₆, hc6_0]
    dsimp [L]
    rw [scalePeriodPair_g₃, hg₃]
    norm_num
  have hL_CM : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    rw [mem_scalePeriodPair_lattice] at hω ⊢
    have : c⁻¹ * (Complex.I * ω) = Complex.I * (c⁻¹ * ω) := by ring
    rw [this]
    exact hImem _ hω
  obtain ⟨n, hn⟩ := hW (Rat.castHom ℂ) L ⟨hLg₂, hLg₃⟩ Complex.I hL_CM
  have him := congrArg Complex.im hn
  simp at him

/-- `WithoutComplexMultiplication` is genuinely FALSE on `ofJ0 ℚ` (`Y² + Y = X³`, `j = 0`). -/
theorem not_withoutCM_ofJ0 :
    ¬ WithoutComplexMultiplication (WeierstrassCurve.ofJ0 ℚ) := by
  intro hW
  let ζ : ℂ := (-1 + Complex.I * ↑(Real.sqrt 3)) / 2
  have hζ_im : 0 < ζ.im := by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp [ζ, hs]
  have hζ_sq : ζ ^ 2 = -ζ - 1 := by
    have hs2 : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    calc ζ ^ 2
        = (1 - 2 * Complex.I * ↑(Real.sqrt 3) +
            Complex.I ^ 2 * (↑(Real.sqrt 3) : ℂ) ^ 2) / 4 := by dsimp [ζ]; ring
      _ = (1 - 2 * Complex.I * ↑(Real.sqrt 3) + (-1) * 3) / 4 := by rw [Complex.I_sq, hs2]
      _ = -ζ - 1 := by dsimp [ζ]; ring
  have hζ_cube : ζ ^ 3 = 1 := by
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ = ζ * (-ζ - 1) := by rw [hζ_sq]
      _ = -(ζ ^ 2) - ζ := by ring
      _ = 1 := by rw [hζ_sq]; ring
  let z0 : UpperHalfPlane := ⟨ζ, hζ_im⟩
  let L0 := ofUpperHalfPlane z0
  have hζmem : ∀ ω ∈ L0.lattice, ζ * ω ∈ L0.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    rw [PeriodPair.mem_lattice]
    refine ⟨n - m, -m, ?_⟩
    simp only [L0, ofUpperHalfPlane, z0, Int.cast_sub, Int.cast_neg]
    calc ((n : ℂ) - (m : ℂ)) * ζ + -(m : ℂ) * 1
        = (m : ℂ) * (-ζ - 1) + (n : ℂ) * ζ := by ring
      _ = (m : ℂ) * ζ ^ 2 + (n : ℂ) * ζ := by rw [hζ_sq]
      _ = ζ * ((m : ℂ) * ζ + (n : ℂ) * 1) := by ring
  have hζ2mem : ∀ ω ∈ L0.lattice, ζ ^ 2 * ω ∈ L0.lattice := by
    intro ω hω
    have : ζ ^ 2 * ω = ζ * (ζ * ω) := by ring
    rw [this]
    exact hζmem _ (hζmem _ hω)
  let mulζEquiv : L0.lattice ≃ L0.lattice :=
    { toFun := fun l => ⟨ζ * l.1, hζmem l.1 l.2⟩
      invFun := fun l => ⟨ζ ^ 2 * l.1, hζ2mem l.1 l.2⟩
      left_inv := fun l => Subtype.ext (by
        calc ζ ^ 2 * (ζ * l.1) = ζ ^ 3 * l.1 := by ring
          _ = l.1 := by rw [hζ_cube]; ring)
      right_inv := fun l => Subtype.ext (by
        calc ζ * (ζ ^ 2 * l.1) = ζ ^ 3 * l.1 := by ring
          _ = l.1 := by rw [hζ_cube]; ring) }
  have hG4 : L0.G 4 = 0 := by
    have hrel : L0.G 4 = ζ⁻¹ * L0.G 4 := by
      conv_lhs => rw [PeriodPair.G, ← mulζEquiv.tsum_eq]
      conv_rhs => rw [PeriodPair.G, ← tsum_mul_left]
      congr with l
      have hζ4 : ζ ^ 4 = ζ := by
        calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
          _ = ζ := by rw [hζ_cube, one_mul]
      rw [show (mulζEquiv l : ℂ) = ζ * l.1 from rfl, mul_pow, hζ4, mul_inv]
    have hsub : (1 - ζ⁻¹) * L0.G 4 = 0 := by linear_combination hrel
    have hne1 : 1 - ζ⁻¹ ≠ 0 := by
      intro h0
      have hζ1 : ζ = 1 := inv_eq_one.mp (sub_eq_zero.mp h0).symm
      rw [hζ1] at hζ_im
      simp at hζ_im
    exact (mul_eq_zero.mp hsub).resolve_left hne1
  have hg₂ : L0.g₂ = 0 := by simp [PeriodPair.g₂, hG4]
  have hg₃_ne : L0.g₃ ≠ 0 := by
    have hdisc := periodPair_disc_ne_zero L0
    rw [hg₂] at hdisc
    intro h0
    apply hdisc
    simp [h0]
  obtain ⟨c, hc6⟩ := IsAlgClosed.exists_pow_nat_eq (L0.g₃ / (-1 : ℂ)) (by norm_num : 0 < 6)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num)] at hc6
    exact hg₃_ne (div_eq_zero_iff.mp hc6.symm |>.resolve_right (by norm_num))
  let L := scalePeriodPair L0 c hc_ne
  have hLg₂ : L.g₂ = ((WeierstrassCurve.ofJ0 ℚ).map (Rat.castHom ℂ)).c₄ / 12 := by
    rw [WeierstrassCurve.map_c₄, WeierstrassCurve.ofJ0_c₄]
    dsimp [L]
    rw [scalePeriodPair_g₂, hg₂]
    norm_num
  have hLg₃ : L.g₃ = ((WeierstrassCurve.ofJ0 ℚ).map (Rat.castHom ℂ)).c₆ / 216 := by
    have hc6_val : (WeierstrassCurve.ofJ0 ℚ).c₆ = -216 := by
      norm_num [WeierstrassCurve.ofJ0, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    rw [WeierstrassCurve.map_c₆, hc6_val]
    dsimp [L]
    rw [scalePeriodPair_g₃, inv_pow, hc6]
    have h1 : (L0.g₃ / (-1 : ℂ))⁻¹ * L0.g₃ = -1 := by
      field_simp [hg₃_ne]
    rw [h1]
    norm_num
  have hL_CM : ∀ ω ∈ L.lattice, ζ * ω ∈ L.lattice := by
    intro ω hω
    rw [mem_scalePeriodPair_lattice] at hω ⊢
    have : c⁻¹ * (ζ * ω) = ζ * (c⁻¹ * ω) := by ring
    rw [this]
    exact hζmem _ hω
  obtain ⟨n, hn⟩ := hW (Rat.castHom ℂ) L ⟨hLg₂, hLg₃⟩ ζ hL_CM
  have him := congrArg Complex.im hn
  rw [Complex.intCast_im] at him
  exact hζ_im.ne' him

end W2CMAudit

#print axioms W2CMAudit.periodPair_disc_ne_zero
#print axioms W2CMAudit.rationalCMLattice_of_upperHalfPlaneJ
#print axioms W2CMAudit.not_withoutCM_ofJ1728
#print axioms W2CMAudit.not_withoutCM_ofJ0
