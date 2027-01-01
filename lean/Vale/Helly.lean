import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
Pass from the Helly number defined by convex sets to a small covering
subcollection of tagged affine caps. An inequality is required only on E.
The ambient convex constraints can coincide for different retained tags.
-/

namespace Vale

open Finset

/-- Take a small subcover without discarding the row and coordinate tags.
Each convex constraint of the Helly subfamily gets an original retained tag. -/
theorem smallSubcover {V α : Type*} [AddCommGroup V] [Module ℝ V] [Finite α] {n : ℕ}
    (E : Set V) (H : α → Fin (n+1) → V → Prop)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1)) :
    ∀ K : α → Fin (n+1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ S : Finset (α × Fin (n+1)), S.card ≤ n+1 ∧
        (∀ a ∈ S, K a.1 a.2) ∧ ∀ x ∈ E, ∃ a ∈ S, H a.1 a.2 x := by
  classical
  let _ := Fintype.ofFinite α
  intro K cover
  let I := α × Fin (n+1)
  let g (a : I) := (affine a.1 a.2).choose
  let b (a : I) := (affine a.1 a.2).choose_spec.choose
  let C (a : I) := {x : V | g a x ≤ b a}
  have cv (a : I) : Convex ℝ (C a) := convex_halfSpace_le (g a).isLinear (b a)
  have inside (a : I) (x : V) (hx : x ∈ E) : x ∈ C a ↔ ¬ H a.1 a.2 x := by
    rw [(affine a.1 a.2).choose_spec.choose_spec x hx, not_lt]
    rfl
  let kept := univ.filter (fun a : I => K a.1 a.2)
  let family := kept.image C
  have convex : ∀ F ∈ family, Convex ℝ F := by
    intro F hF
    obtain ⟨a, _, rfl⟩ := mem_image.mp hF
    exact cv a
  have miss : ¬ ∃ x ∈ E, ∀ F ∈ family, x ∈ F := by
    rintro ⟨x, hx, all⟩
    obtain ⟨a, j, keep, present⟩ := cover x hx
    have hk : (a, j) ∈ kept := mem_filter.mpr ⟨mem_univ _, keep⟩
    exact (inside (a, j) x hx).mp (all _ (mem_image_of_mem C hk)) present
  obtain ⟨T, sub, size, impossible⟩ := helly.1 family convex miss
  have pick (F : ↥T) : ∃ a ∈ kept, C a = F.val := mem_image.mp (sub F.property)
  let tag (F : ↥T) := (pick F).choose
  let tags := univ.image tag
  refine ⟨tags, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_univ, Fintype.card_coe]
    exact size
  · intro a ha
    obtain ⟨F, _, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (pick F).choose_spec.1).2
  · intro x hx
    by_contra notHit
    refine impossible ⟨x, hx, ?_⟩
    intro F hF
    let f : ↥T := ⟨F, hF⟩
    have eq : C (tag f) = F := (pick f).choose_spec.2
    rw [← eq, inside _ _ hx]
    exact fun hit => notHit ⟨tag f, mem_image_of_mem tag (mem_univ _), hit⟩

end Vale
