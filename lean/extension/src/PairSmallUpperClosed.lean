import PairAllocationTypicalJoin
import PairSmallWorstAssembly
namespace Vale.CompanionSmall
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Complete one-sided upper probability statement of the manuscript
Small Deviations theorem. The exact combination includes the worst
placement and a single high probability event simultaneously over all
parameters in the original small range. The opposite (lower success)
bound is not claimed by this declaration. -/
theorem small_upper_worst_and_random (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D) :
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      (∀ n r t:ℕ,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanWorst d r t n≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)) ∧
      ∃ N:ℕ,∀ n≥N,
      ENNReal.ofReal (1-Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n
      {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)} :=
  small_upper_worst_and_random_of_additive d hd D hD (random_small_one_sided_additive d hd D hD)
end
end Vale.CompanionSmall
