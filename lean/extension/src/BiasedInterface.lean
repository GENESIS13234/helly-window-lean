import ConditionalSmallSuccess
import TraceBaseMass
import FairScale

namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionPacking
open scoped Classical
noncomputable section

/-- The two independently written local-oracle interfaces are exactly
the same Bernoulli probability and trace event. -/
theorem biased_mass_interface {d:ℕ} {Q C B:ℝ}
    (H : ∀ n:ℕ, ∀ P:Fin n→Vale.Companion.Point d,
        ∀ z:ℝ,1≤z → Q*z≤n →
          ∀ l:ℕ,0<l → ∀ q:ℕ,q≤l →
            Real.exp (-C*z)≤biasedProb ((q:ℝ)/l)
              (goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l)
                (B*Real.sqrt n/z^beta d))) :
    UniformBiasedTraceMass d Q C B := by
  classical
  intro n P z hz hsize l hl q hq
  have h := H n P z hz hsize l hl q hq
  refine h.trans (le_of_eq ?_)
  unfold biasedProb
  apply sum_congr rfl
  intro w _
  let G := goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l) (B*Real.sqrt n/z^beta d) w
  change (if G then iid ((q:ℝ)/l) w else 0) = _
  by_cases hg : G
  · rw [if_pos hg, if_pos (show ∀ T∈halfspaceFamily P,
      |∑ j∈T,zcoin ((q:ℝ)/l) (w j)|≤B*Real.sqrt n/Real.rpow z (1/(2*(d:ℝ))) from hg)]
  · rw [if_neg hg, if_neg (show ¬∀ T∈halfspaceFamily P,
      |∑ j∈T,zcoin ((q:ℝ)/l) (w j)|≤B*Real.sqrt n/Real.rpow z (1/(2*(d:ℝ))) from hg)]

end
end Vale.CompanionSmall
