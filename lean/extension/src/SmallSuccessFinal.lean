import BiasedInterface
import BiasedMany

namespace Vale.CompanionSmall
open Finset Vale.WindowLog
open scoped Classical
noncomputable section

/-- Unconditional lower success-probability estimate, after discharging
the entire local biased-split premise by the real many-colourings theorem. -/
theorem small_success_log (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D) :
    ∃ A C' m₀:ℝ, 0<A ∧ 0<C' ∧ 0<m₀ ∧
      ∀ n r t:ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
        (0<Vale.Companion.euclideanWorst d r t n ∧
          -Real.log (Vale.Companion.euclideanWorst d r t n) ≤ C'*(r:ℝ)*Vale.Companion.U d n r t) ∧
        ∀ P:Fin n→Vale.Companion.Point d,
          0<Vale.Companion.euclideanPlacementProbability d n r t P ∧
          -Real.log (Vale.Companion.euclideanPlacementProbability d n r t P)≤C'*(r:ℝ)*Vale.Companion.U d n r t := by
  obtain ⟨Q,C,B,hQ,hC,hB,H⟩ := biased_many_colorings d hd
  have oracle : UniformBiasedTraceMass d Q C B := biased_mass_interface H
  exact small_success_log_of_biased d hd hQ hC hB oracle D hD

end
end Vale.CompanionSmall
