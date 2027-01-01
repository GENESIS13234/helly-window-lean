import Vale.WindowTargets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
namespace Vale
open Finset

/-- Exact negative control. If there aren't t+1 labels per colour in total,
every colouring on every nonempty E has a failing deletion. -/
theorem windowWorst_zero_of_too_few {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {n r t : ℕ} (hr : 0 < r)
    (hf : n < r*(t+1)) : windowWorst E r t n = 0 := by
  classical
  have fail (P : Fin n → ↥E) (w : Fin n → Fin r) : WindowFail E t P w := by
    let A (a : Fin r) := univ.filter (fun j : Fin n => w j = a)
    have total : ∑ a, (A a).card = n := by
      have H := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin r))) (f := w) (fun _ _ => mem_univ _)
      simpa [A] using H.symm
    have thin : ∃ a, (A a).card ≤ t := by
      by_contra! dense
      have H : (∑ _a : Fin r, (t+1)) ≤ ∑ a, (A a).card := by
        apply Finset.sum_le_sum
        intro a _
        exact dense a
      simp [total, Nat.not_le.mpr hf] at H
    obtain ⟨a, ha⟩ := thin
    refine ⟨A a, ha, ?_⟩
    rintro ⟨x, _, all⟩
    have empty : {y | ∃ j, j ∉ A a ∧ w j = a ∧ (P j).val = y} = (∅ : Set V) := by
      ext y
      exact iff_of_false (fun ⟨j, hj, hw, _⟩ => hj (mem_filter.mpr ⟨mem_univ _, hw⟩))
        (Set.notMem_empty _)
    have mem := all a
    rw [empty, convexHull_empty] at mem
    exact mem
  obtain ⟨P, H⟩ := (windowWorst_spec E ne r t n hr).1
  have all : windowBad E r t n P = univ := eq_univ_of_forall
    (fun w => (windowBad_spec E r t n P w).2 (fail P w))
  rw [all, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    div_self (pow_ne_zero _ (Nat.cast_pos.mpr hr).ne')] at H
  linarith

/-- Positive control, checking that one common point in E and a deletion
budget quantified as ≤ t (not =t) do not force failure in all instances. -/
theorem singleton_good_word {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : V) : ¬ WindowFail ({v} : Set V) 0
      (fun _ : Fin 2 => (⟨v, rfl⟩ : ↥({v} : Set V))) (fun a : Fin 2 => a) := by
  rintro ⟨D, size, fail⟩
  have empty : D = ∅ := card_eq_zero.mp (by omega)
  apply fail
  refine ⟨v, rfl, fun a => subset_convexHull ℝ _ ?_⟩
  exact ⟨a, by simp [empty], rfl, rfl⟩

/-- Control for the 'least positive' vs 'least natural' convention:
for a nonempty E the allowed empty convex set already rules out h = 0. -/
theorem restrictedHelly_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) : ¬ RestrictedHelly E 0 := by
  classical
  intro H
  let S : Finset (Set V) := {∅}
  have cv : ∀ F ∈ S, Convex ℝ F := by
    intro F hF
    have he : F = ∅ := mem_singleton.mp hF
    simpa [he] using (convex_empty : Convex ℝ (∅ : Set V))
  have missing : ¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F := by
    rintro ⟨x, _, all⟩
    exact all ∅ (mem_singleton_self _)
  obtain ⟨U, _, size, impossible⟩ := H.1 S cv missing
  have empty : U = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨x, hx⟩ := ne
  exact impossible ⟨x, hx, by simp [empty]⟩
end Vale
#print axioms Vale.windowWorst_zero_of_too_few
#print axioms Vale.singleton_good_word

#print axioms Vale.restrictedHelly_ne_zero
