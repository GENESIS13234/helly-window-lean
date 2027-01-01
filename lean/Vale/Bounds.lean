import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Powerset

/-!
Counting bounds for the cores and the uncovered labels in Sections 4 and 5.
All masses and thresholds are in raw counts.
-/

namespace Vale

open Finset

/-- In a disjoint family each single core has an upper bound from the
lower bounds on the other cores and the total number of labels. -/
theorem nodeUpper {n N : ℕ} (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (total : ∑ i, b i = (N : ℝ))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lb : ∀ i, b i - W ≤ ((B i).card : ℝ)) (i : Fin (n+1)) :
    ((B i).card : ℝ) ≤ b i + n * W := by
  have dis : (↑(univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint B :=
    fun a _ b _ ne => sep a b ne
  have bound : (∑ j, ((B j).card : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_sum, ← card_biUnion dis, Nat.cast_le]
    simpa only [Fintype.card_fin] using (univ.biUnion B).card_le_univ
  have low : ∑ j ∈ univ.erase i, (b j - W) ≤ ∑ j ∈ univ.erase i, ((B j).card : ℝ) :=
    sum_le_sum fun j _ => lb j
  rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), sum_sub_distrib,
    total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at low
  linarith only [bound, low]

/-- Some member of any covering family contains at least the average
required number of labels from the gap. -/
theorem gapHeavy {n N : ℕ} (U : Finset (Fin N)) (A : Fin (n+1) → Finset (Fin N))
    (cover : ∀ x ∈ U, ∃ j, x ∈ A j) :
    ∃ j, (U.card : ℝ) ≤ ((n : ℝ)+1) * ((A j ∩ U).card : ℝ) := by
  let F (j) := A j ∩ U
  have incl : U ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨j, hj⟩ := cover x hx
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_inter.mpr ⟨hj, hx⟩⟩
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun k => (F k).card)
    ⟨0, mem_univ _⟩
  have count : U.card ≤ ∑ _ : Fin (n+1), (F j).card :=
    (card_le_card incl).trans (card_biUnion_le.trans (sum_le_sum hj))
  have real := Nat.cast_le (α := ℝ) |>.mpr count
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at real
  exact ⟨j, real⟩

end Vale
