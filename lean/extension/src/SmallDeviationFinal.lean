import ConditionalJoin
import SmallSuccessFinal
import PairSmallUpperClosed

namespace Vale.CompanionSmall
noncomputable section

/-- Exact original small-deviation target, with all statistical premises
discharged by the independent actual probability proofs. -/
theorem smallDeviation : Vale.Companion.SmallDeviationTarget := by
  intro d hd D hD
  exact small_deviation_join d D (small_success_log d hd D hD)
    (small_upper_worst_and_random d hd D hD)

end
end Vale.CompanionSmall
