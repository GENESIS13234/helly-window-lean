import CompanionFullLarge
import CompanionThresholdBridge
import CompanionHelly

namespace Vale.Companion

/-- The original Euclidean growing-tolerance large-deviation theorem. -/
theorem largeDeviation : LargeDeviationTarget :=
  Vale.CompanionLarge.euclideanLargeDeviation_full

/-- The original finite-Helly growing-tolerance large-deviation theorem. -/
theorem finiteHellyLargeDeviation : FiniteHellyLargeDeviationTarget :=
  Vale.CompanionLarge.finiteHellyLargeDeviation_full

/-- All threshold assertions in the original Corollary 2. -/
theorem threshold : ThresholdTarget :=
  threshold_of_largeDeviation largeDeviation

/-- Both logarithmic rate-regime statements following Corollary 2. -/
theorem rateRegimes : RateRegimesTarget :=
  rateRegimes_of_largeDeviation largeDeviation

/-- The original Helly coefficient theorem, with finite and infinite cases. -/
theorem hellyCoefficient : HellyCoefficientTarget :=
  ⟨finiteHellyLargeDeviation, leadingHellyCoefficient, infiniteHelly⟩

end Vale.Companion

#print axioms Vale.Companion.largeDeviation
#print axioms Vale.Companion.finiteHellyLargeDeviation
#print axioms Vale.Companion.threshold
#print axioms Vale.Companion.rateRegimes
#print axioms Vale.Companion.hellyCoefficient
