import Multicolour

namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Exact optimal-order deterministic existence upper correction, with only
the stated hereditary partial-colouring oracle as premise. -/
theorem existence_correction_upper_of_partial (d : ℕ) (hd : 2≤d)
    (H:ℝ) (hp:0<H) (oracle:PartialColorOracle d H) :
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, ∀ t≥t₀, ∀ r : ℕ, 2≤r →
      ∃ n:ℕ, Vale.Companion.ExistsQuantile d r t n ∧
        (n:ℝ)-(r:ℝ)*t ≤ C*(r:ℝ)*Real.rpow (t:ℝ) (Vale.Companion.alpha d) := by
  obtain ⟨K,hK,disc⟩ := partial_to_multicolour hd hp oracle
  exact existence_correction_upper_of_discrepancy d hd K hK disc

end
end Vale.CompanionSmall
