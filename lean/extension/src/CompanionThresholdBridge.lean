import CompanionThresholdBridgeCore
import CompanionRateRegimeWrapper
import CompanionLargeLower

namespace Vale.Companion
open Filter
open scoped Topology

/-- Unconditional low-rate threshold, discharged by the actual simplex bound. -/
theorem rateThresholdLow (d : ℕ) (n t : ℕ→ℕ) (valid : RateSequence n t) (C : ℝ)
    (C2 : 2≤C)
    (low : ∀ᶠ r : ℕ in atTop, rate (n r) r (t r) ≤
      (d+1:ℝ)*Real.log (r:ℝ)-(d+1:ℝ)*(C+3)*Real.log (Real.log (r:ℝ))) :
    Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 0) :=
  rateThresholdLow_of_simplex CompanionLarge.simplex_growing_t d n t valid C C2 low

/-- Exactly the original ThresholdTarget, conditional solely on LargeDeviationTarget. -/
theorem threshold_of_largeDeviation (ld : LargeDeviationTarget) : ThresholdTarget :=
  threshold_of_largeDeviation_and_simplex ld CompanionLarge.simplex_growing_t

/-- The low side of the growing-tolerance threshold is unconditional as
well: the simplex witness and analytical rate comparison suffice. -/
theorem growingToleranceThresholdLow (d : ℕ) (n t : ℕ→ℕ)
    (valid : RateSequence n t)
    (growth : Tendsto (fun r : ℕ => (t r:ℝ)/Real.log (r:ℝ)) atTop atTop)
    (ε : ℝ) (ep : 0<ε) (e1 : ε<1)
    (low : ∀ᶠ r : ℕ in atTop, excess (n r) r (t r) ≤
      (1-ε)*Real.sqrt (2*(d+1:ℝ)*(t r:ℝ)*Real.log (r:ℝ))) :
    Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 0) := by
  let C : ℝ := 2
  let B : ℝ := (d+1:ℝ)*(C+3)
  have Bp : 0<B := by dsimp [B,C]; positivity
  have H := (growing_t_rate_margins d n t valid growth ε ep e1).2 low
  have margin := linear_margin logColour_tendsto (show 0<(d+1:ℝ) by positivity) Bp ep
  apply rateThresholdLow d n t valid C (by norm_num [C])
  filter_upwards [margin,H] with r h h'
  dsimp [B] at h
  nlinarith only [h,h']

theorem downstream_of_largeDeviation (ld : LargeDeviationTarget) :
    ThresholdTarget ∧ RateRegimesTarget :=
  ⟨threshold_of_largeDeviation ld,rateRegimes_of_largeDeviation ld⟩

#print axioms growingToleranceThresholdLow
#print axioms downstream_of_largeDeviation
#print axioms threshold_of_largeDeviation
#print axioms rateThresholdLow
#print axioms rateRegimes_of_largeDeviation
end Vale.Companion
