import RecursionUpper
import SharpOracle
import GridObstruction

namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- The unconditional multicolour discrepancy theorem: the hereditary
partial-colouring premise is discharged by the sharp metric-chain proof. -/
theorem sharp_multicolour_discrepancy (d : ℕ) (hd : 2≤d) :
    ∃ K:ℝ, 0<K ∧ UniformMulticolourDiscrepancy d K := by
  obtain ⟨H,hH,horacle⟩ := sharp_partial_color_oracle d hd
  exact partial_to_multicolour hd hH horacle

theorem existence_correction_upper (d : ℕ) (hd : 2≤d) :
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, ∀ t≥t₀, ∀ r : ℕ, 2≤r →
      ∃ n:ℕ, Vale.Companion.ExistsQuantile d r t n ∧
        (n:ℝ)-(r:ℝ)*t ≤ C*(r:ℝ)*Real.rpow (t:ℝ) (Vale.Companion.alpha d) := by
  obtain ⟨K,hK,hdisc⟩ := sharp_multicolour_discrepancy d hd
  exact existence_correction_upper_of_discrepancy d hd K hK hdisc

/-- Both sides of the exact original deterministic existence correction
target. No partial-colouring, discrepancy or lower-bound premise remains. -/
theorem existenceCorrection : Vale.Companion.ExistenceCorrectionTarget := by
  intro d hd
  obtain ⟨C,hC,t₀,hup⟩ := existence_correction_upper d hd
  obtain ⟨c,hc,hlo⟩ := existence_correction_lower d hd
  refine ⟨c,C,hc,hC,max t₀ 1,?_⟩
  intro t ht r hr
  obtain ⟨n,hn,upper⟩ := hup t ((le_max_left _ _).trans ht) r hr
  exact ⟨n,hn,hlo t ((le_max_right _ _).trans ht) r n hr hn,upper⟩

end
end Vale.CompanionSmall
