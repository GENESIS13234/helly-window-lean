import CompanionMainResults
import ExistenceCorrectionFinal
import SmallDeviationFinal

namespace Vale.Companion

/-- All seven exact frozen target predicates representing the numbered
theorems, corollaries and the two rate-regime statements of the companion.
These are the actual original probability and existence definitions. -/
theorem allNumbered :
    LargeDeviationTarget ∧ FiniteHellyLargeDeviationTarget ∧
    ThresholdTarget ∧ RateRegimesTarget ∧ HellyCoefficientTarget ∧
    SmallDeviationTarget ∧ ExistenceCorrectionTarget :=
  ⟨largeDeviation, finiteHellyLargeDeviation, threshold, rateRegimes,
   hellyCoefficient, Vale.CompanionSmall.smallDeviation,
   Vale.CompanionSmall.existenceCorrection⟩

end Vale.Companion
#print axioms Vale.Companion.allNumbered
#check Vale.Companion.allNumbered
