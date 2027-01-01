import CompanionTargets
import Mathlib.Data.Nat.Find
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Exact existence lower/upper quantile definition from a genuinely
successful sample size. -/
theorem existence_quantile_of_configuration_bound {d r t M : ℕ}
    (Mpos : 0<M) (H : ∀ P : Fin M → ↥(Set.univ : Set (Vale.Companion.Point d)),
      ∃ w : Fin M → Fin r, ¬ WindowFail Set.univ t P w) :
    ∃ n, Vale.Companion.ExistsQuantile d r t n ∧ n≤M := by
  classical
  let p (k : ℕ) : Prop := 0<k ∧ ∀ P : Fin k → ↥(Set.univ : Set (Vale.Companion.Point d)),
      ∃ w : Fin k → Fin r, ¬ WindowFail Set.univ t P w
  have ex : ∃ k, p k := ⟨M,Mpos,H⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex, ?_⟩,Nat.find_min' ex ⟨Mpos,H⟩⟩
  intro k hk
  exact Nat.find_min' ex hk


end
end Vale.CompanionSmall
