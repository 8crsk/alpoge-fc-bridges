import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Order.Real

/-!
N8 semantic-audit checks for the six risk-2 Alpöge statements.
These are convention/guard checks, not proofs of any Alpöge statement.
-/

namespace N8Checks

open scoped ENNReal

theorem ereal_top_sub_top : (⊤ : EReal) - ⊤ = ⊥ := by
  exact EReal.sub_top ⊤

theorem ennreal_top_sub_top :
    ((⊤ : ℝ≥0∞) : EReal) - ((⊤ : ℝ≥0∞) : EReal) = ⊥ := by
  simp [EReal.coe_ennreal_top]

theorem sInf_empty_nat : sInf (∅ : Set ℕ) = 0 := Nat.sInf_empty

theorem sSup_univ_nat : sSup (Set.univ : Set ℕ) = 0 := by
  apply Nat.sSup_of_not_bddAbove
  intro ⟨n, hn⟩
  exact not_le_of_gt (Nat.lt_succ_self n) (hn (Set.mem_univ (n + 1)))

theorem sInf_empty_real : sInf (∅ : Set ℝ) = 0 := Real.sInf_empty

theorem sInf_empty_ereal : sInf (∅ : Set EReal) = ⊤ := sInf_empty

theorem limUnder_is_epsilon (f : Filter ℕ) (g : ℕ → ℝ) :
    Filter.limUnder f g = Classical.epsilon (fun x : ℝ => f.map g ≤ nhds x) := rfl

theorem not_isGLB_empty_sInf_real :
    ¬ IsGLB (∅ : Set ℝ) (sInf (∅ : Set ℝ)) := by
  rw [sInf_empty_real]
  intro h
  have h1 : (1 : ℝ) ≤ 0 := h.2 (by
    intro _ hx
    exact False.elim (Set.notMem_empty _ hx))
  linarith

theorem finsum_one_nat : ∑ᶠ _ : ℕ, (1 : ℤ) = 0 := by
  classical
  rw [finsum_def']
  split_ifs with h
  · exfalso
    have hsup : Function.support ((fun _ : ℕ => (1 : ℤ)) ∘ PLift.down) = Set.univ := by
      ext x
      simp [Function.support]
    have hfin : (Set.univ : Set (PLift ℕ)).Finite := by
      simpa [Function.HasFiniteSupport, hsup] using h
    exact Set.infinite_univ.not_finite hfin
  · rfl

theorem ereal_top_toReal : EReal.toReal (⊤ : EReal) = 0 := EReal.toReal_top

theorem ennreal_top_toReal : ENNReal.toReal (⊤ : ENNReal) = 0 := ENNReal.toReal_top

end N8Checks
