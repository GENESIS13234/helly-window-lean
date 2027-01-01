import PairAllocationBadMassFinal
import PairPlacementBound4
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section

/-- Actual geometric high-probability upper bound for full success,
with an exponentially small additive exceptional allocation mass. -/
theorem random_small_one_sided_additive (d:ℕ) (hd:2≤d) (D₀:ℝ) (hD:1≤D₀) :
    ∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D₀ 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
           Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P}
      ≤ENNReal.ofReal (Real.exp (-c*n/40)) := by
  obtain ⟨c,m₀,hc,hm₀,hbad⟩:=random_small_badMass_bound d hd D₀ hD
  let m₁:=max m₀ (max (64*D₀^2) (max 1 (1:ℝ)))
  refine ⟨c,m₁,hc,hm₀.trans (le_max_left _ _),?_⟩
  intro n r t hs
  have hsmall:Vale.Companion.SmallRange d n r t D₀ 1 m₀ :=
    ⟨hs.1,hs.2.1,(le_max_left _ _).trans hs.2.2.1,hs.2.2.2⟩
  have hrange:Vale.Companion.SmallRange d n r t D₀ 1 (max (64*D₀^2) (max 1 (1:ℝ))) :=
    ⟨hs.1,hs.2.1,(le_max_right _ _).trans hs.2.2.1,hs.2.2.2⟩
  refine (measure_mono ?_).trans (hbad n r t hsmall)
  intro P hP
  change Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
    Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P at hP
  have hh:=placement_probability_badMass P D₀ 1 c hd hD hc hrange
  change Real.exp (-c*n/40)<badMass (r:=r) (t:=t) P (Vale.Companion.excess n r t) c
  linarith
end
end Vale.CompanionSmall
