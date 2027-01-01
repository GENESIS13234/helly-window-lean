import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset

/-!
Challenge statements for Lemma 5, page 4. Only this separate task file
has intentional holes. No solution imports the challenge.
-/

namespace Vale

theorem lemma5a {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (S : Finset (Fin L)) (hs : S.card = n + 1) :
    ∃ f : Fin (n + 1) → Fin L,
      (∀ j, f j ∈ S) ∧ (∀ j, j ≠ i → f j ≠ f i) ∧ ∀ x ∈ E, ∃ j, H (f j) j x := by
  sorry

theorem lemma5b {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (size : (n + 1) * n ^ n + (n + 1) ≤ L) :
    ∃ f g : Fin (n + 1) → Fin L,
      (∀ x ∈ E, ∃ j, H (f j) j x) ∧ (∀ x ∈ E, ∃ j, H (g j) j x) ∧
      f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j ∧ f j ≠ f i ∧ f j ≠ g i := by
  sorry

end Vale
