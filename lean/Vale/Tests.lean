import Vale.Recombination
import Vale.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Vale
open Finset

/-- All mixed core gaps are fixed before the choice of undetected rows.
The inner approximation property is used only at error 1/(2h). -/
theorem fixedTests {n L N C : ℕ} {α : Type*}
    (F : Fin L → Fin (n+1) → Finset (Fin N))
    (T : α → Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (low : ∀ a j, b j - W ≤ ((F a j).card : ℝ))
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧ 2 * ((n : ℝ)+1) * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ tests : Finset (Fin (n+1) × Finset (Fin N)),
      tests.card ≤ L^(n+1) * ((n+1)*C) ∧
      (∀ z ∈ tests, b z.1 + W ≤ (z.2.card : ℝ)) ∧
      ∀ (f : Fin (n+1) → Fin L) (t : Fin (n+1) → α),
        (∀ j, F (f j) j ⊆ T (t j) j) →
        (∀ x, ∃ j, x ∈ T (t j) j) →
        (∀ z ∈ tests, ¬ z.2 ⊆ T (t z.1) z.1) →
        ((univ \ univ.biUnion (fun j => F (f j) j)).card : ℝ) ≤ 4 * ((n : ℝ)+1) * W := by
  classical
  let U (f : Fin (n+1) → Fin L) := (univ : Finset (Fin N)) \ univ.biUnion (fun j => F (f j) j)
  have aux (f) : ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧
      ((U f).Nonempty → ∀ t j, ∃ X ∈ lib, X ⊆ T t j ∩ U f ∧
        2 * ((n : ℝ)+1) * (((T t j ∩ U f).card : ℝ) - X.card) ≤ (U f).card) := by
    by_cases hu : (U f).Nonempty
    · obtain ⟨s,hs,he⟩ := approx _ hu
      exact ⟨s,hs,fun _ => he⟩
    · exact ⟨∅,by simp,fun hn => (hu hn).elim⟩
  let lib f := (aux f).choose
  let add (f : Fin (n+1) → Fin L) (j : Fin (n+1)) (X : Finset (Fin N)) := (j,F (f j) j ∪ X)
  let menu f := univ.biUnion (fun j => (lib f).image (add f j))
  let allTests := univ.biUnion menu
  let tests := allTests.filter (fun z => b z.1 + W ≤ (z.2.card : ℝ))
  have num : allTests.card ≤ L^(n+1) * ((n+1)*C) := by
    have lim (f) : (menu f).card ≤ (n+1) * C := by
      have h := card_biUnion_le_card_mul univ (fun j => (lib f).image (add f j)) C
        (fun _ _ => card_image_le.trans (aux f).choose_spec.1)
      simpa only [menu,card_univ,Fintype.card_fin] using h
    have h := card_biUnion_le_card_mul univ menu ((n+1)*C) (fun f _ => lim f)
    simpa only [allTests,card_univ,Fintype.card_fun,Fintype.card_fin] using h
  refine ⟨tests, (card_filter_le _ _).trans num, fun z hz => (mem_filter.mp hz).2, ?_⟩
  intro f t hsub cover misses
  change ((U f).card : ℝ) ≤ _
  apply le_of_not_gt
  intro big
  have hu : (U f).Nonempty := by
    apply card_pos.mp
    have hu' : (0 : ℝ) < (U f).card := lt_of_le_of_lt (by positivity) big
    exact_mod_cast hu'
  obtain ⟨j,hj⟩ := gapHeavy (U f) (fun j => T (t j) j) (fun x _ => cover x)
  obtain ⟨X,hX,sub,err⟩ := (aux f).choose_spec.2 hu (t j) j
  have hmass : 2 * W ≤ (X.card : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)+1 by positivity)
    linarith only [big, hj, err]
  have hdis : Disjoint (F (f j) j) X := by
    apply disjoint_left.mpr
    intro x hf hx
    exact (mem_sdiff.mp (mem_inter.mp (sub hx)).2).2 (mem_biUnion.mpr ⟨j,mem_univ _,hf⟩)
  have hsize : b j + W ≤ ((F (f j) j ∪ X).card : ℝ) := by
    rw [card_union_of_disjoint hdis, Nat.cast_add]
    linarith only [low (f j) j, hmass]
  have listed : add f j X ∈ allTests := mem_biUnion.mpr
    ⟨f,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨X,hX,rfl⟩⟩⟩
  apply misses (add f j X) (mem_filter.mpr ⟨listed,hsize⟩)
  exact union_subset (hsub j) (fun _ hx => (mem_inter.mp (sub hx)).1)

end Vale
