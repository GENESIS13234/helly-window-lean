import CompanionActualTail
import CompanionSplitNoise
import CompanionLargeLower
import CompanionEuclidean

namespace Vale.CompanionLarge
open Vale.CompanionUpper Vale.CompanionPacking

/-- Unconditional original finite-Helly large-deviation upper direction. -/
theorem finiteHellyLargeDeviation_upper :
    ∀ h : ℕ, 0 < h →
      ∃ U J₀ : ℝ, 0 < U ∧ 0 < J₀ ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
        ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t:ℝ) ≤ Vale.Companion.mean n r →
        J₀ ≤ Vale.Companion.rate n r t →
        let R := Vale.Companion.R h n r t
        let Q := Vale.Companion.Q n r t
        let p := Vale.windowWorst E r t n
        0 < p ∧ -Real.log p ≤ Real.rpow Q U * min R (R^h) := by
  intro h hh
  obtain ⟨A₀,hA,split⟩ := Vale.CompanionBiased.uniform_split_from_growth (hellyGrowthC h) (hellyGrowthV h)
    (hellyGrowthV_pos hh) (hellyGrowthC_nonneg h)
  exact finiteHelly_upper_from_uniform_family h hh (hellyGrowthC h)
    (max 1 (oneColourConst (hellyGrowthC h) (hellyGrowthV h)))
    (hellyGrowthV h) (16*hellyGrowthV h) (hellyGrowthC_nonneg h) (hellyGrowthV_pos hh)
    (le_max_left _ _)
    (fun V _ _ _ E ne hel n P => unionTraces_hellyGrowth P ne hel)
    A₀ hA split
    (uniform_growing_from_oneColour (hellyGrowthC h) (hellyGrowthV h)
      (hellyGrowthC_nonneg h) (hellyGrowthV_pos hh))

/-- The entire original two-sided growing-tolerance finite-Helly target. -/
theorem finiteHellyLargeDeviation_full : Vale.Companion.FiniteHellyLargeDeviationTarget := by
  intro h hh
  obtain ⟨L,Jl,Lp,Jlp,lower⟩ := finiteHellyLargeDeviation_lower_log h hh
  obtain ⟨U,Ju,Up,Jup,upper⟩ := finiteHellyLargeDeviation_upper h hh
  refine ⟨max L U,max Jl Ju,Lp.trans_le (le_max_left _ _),Jlp.trans_le (le_max_left _ _),?_⟩
  intro V _ _ _ E ne hel n r t hn hr ht hJ
  let Q := Vale.Companion.Q n r t
  let R := Vale.Companion.R h n r t
  let p := Vale.windowWorst E r t n
  have Q1 : 1≤Q := by
    change 1≤2+Vale.Companion.rate n r t
    linarith [(le_max_left Jl Ju).trans hJ]
  have Rn : 0≤R := by dsimp [R,Vale.Companion.R]; positivity
  have mn : 0≤min R (R^h) := le_min Rn (pow_nonneg Rn _)
  obtain ⟨pp,up⟩ := upper V E ne hel n r t hn hr ht ((le_max_right _ _).trans hJ)
  have lo := lower V E ne hel n r t hn hr ht ((le_max_left _ _).trans hJ) pp
  refine ⟨pp,?_,?_⟩
  · change Real.rpow Q (-(max L U))*min R (R^h)≤-Real.log p
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le Q1
      (neg_le_neg (le_max_left L U))) mn).trans lo
  · change -Real.log p≤Real.rpow Q (max L U)*min R (R^h)
    exact up.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le Q1 (le_max_right L U)) mn)

/-- The original Euclidean large-deviation theorem follows by the exact
Euclidean Helly number, without a modified definition of the probability. -/
theorem euclideanLargeDeviation_full : Vale.Companion.LargeDeviationTarget := by
  intro d hd
  obtain ⟨C,J₀,Cp,Jp,H⟩ := finiteHellyLargeDeviation_full (d+1) (by omega)
  refine ⟨C,J₀,Cp,Jp,?_⟩
  intro n r t hn hr ht hJ
  exact H (Vale.Companion.Point d) Set.univ Set.univ_nonempty
    (Vale.Companion.euclideanHelly d) n r t hn hr ht hJ

end Vale.CompanionLarge

#print axioms Vale.CompanionLarge.uniform_growing_from_oneColour
#print axioms Vale.CompanionLarge.finiteHellyLargeDeviation_upper
#print axioms Vale.CompanionLarge.finiteHellyLargeDeviation_full
#print axioms Vale.CompanionLarge.euclideanLargeDeviation_full
