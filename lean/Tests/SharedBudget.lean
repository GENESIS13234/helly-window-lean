import Vale.WindowTargets
import Vale.Witness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Vale.WindowFour
open Finset
def E : Set ℝ := {0, 1}
def z (i : Fin 2) : ℝ := if i = 0 then 0 else 1
def C (i : Fin 2) : Set ℝ := if i = 0 then {1} else {0}
def sites (j : Fin 4) : Fin 2 := if j < 2 then 0 else 1
private theorem hz (i) : z i ∈ E := by fin_cases i <;> norm_num [z,E]
def PAt (s : Fin 4 → Fin 2) (j : Fin 4) : ↥E := ⟨z (s j), hz _⟩
abbrev P := PAt sites
def failAt (s : Fin 4 → Fin 2) (w : Fin 4 → Fin 2) : Prop :=
  ∃ D : Finset (Fin 4), D.card ≤ 1 ∧
    ¬ ∃ i : Fin 2, ∀ c : Fin 2, ∃ j : Fin 4, j ∉ D ∧ w j = c ∧ s j = i
abbrev finiteFail := failAt sites

/-- Crossing from the real convex-hull event to the minor finite predicate.
The outer shared deletion D is unchanged on both sides. -/
theorem failAt_iff (s w : Fin 4 → Fin 2) : WindowFail E 1 (PAt s) w ↔ failAt s w := by
  have cv (i) : Convex ℝ (C i) := by
    fin_cases i <;> simp only [C, Fin.isValue] <;>
      exact convex_singleton _
  have miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i := by
    rintro ⟨x, _, H⟩
    have a := H 0
    have b := H 1
    norm_num [C] at a b
    linarith
  have oth (i j) (hne : i ≠ j) : z i ∈ C j := by
    fin_cases i <;> fin_cases j <;> norm_num [z,C] at *
  unfold WindowFail failAt
  apply exists_congr
  intro D
  exact and_congr_right (fun _ => not_congr
    (witnessIntersection E C z cv miss hz oth s w D))

theorem fail_iff (w : Fin 4 → Fin 2) : WindowFail E 1 P w ↔ finiteFail w := failAt_iff sites w

instance (s w : Fin 4 → Fin 2) : Decidable (failAt s w) := by
  unfold failAt
  infer_instance
def failed : Finset (Fin 4 → Fin 2) := univ.filter finiteFail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem four16 :
    (windowBad E 2 1 4 P).card = 12 ∧
    ((univ : Finset (Fin 4 → Fin 2)) \ windowBad E 2 1 4 P).card = 4 ∧
    Fintype.card (Fin 4 → Fin 2) = 16 := by
  have matchSets : windowBad E 2 1 4 P = failed := by
    ext w
    rw [windowBad_spec, fail_iff]
    simp [failed]
  rw [matchSets]
  decide

/-- Exact probability on this input, not an assertion about the minimum
over all inputs. -/
theorem probabilities :
    ((windowBad E 2 1 4 P).card : ℝ) / 2^4 = 3/4 ∧
    1 - ((windowBad E 2 1 4 P).card : ℝ) / 2^4 = 1/4 := by
  rw [four16.1]
  norm_num

/-- The mixed word 0101 succeeds only by allowing the common site to move:
it has no single site that works for every deletion of at most one label. -/
def alternating (j : Fin 4) : Fin 2 := if j = 0 ∨ j = 2 then 0 else 1
set_option maxRecDepth 100000 in
theorem changing_site :
    (¬ WindowFail E 1 P alternating) ∧
    ¬ ∃ i : Fin 2, ∀ D : Finset (Fin 4), D.card ≤ 1 →
      ∀ c : Fin 2, ∃ j : Fin 4, j ∉ D ∧ alternating j = c ∧ sites j = i := by
  rw [fail_iff]
  decide

/- Giving each colour its own budget instead of one total budget would
also misclassify this successful word: one deletion of each colour suffices
to destroy every common site. -/
set_option maxRecDepth 100000 in
theorem shared_budget_distinction :
    (¬ WindowFail E 1 P alternating) ∧
    ∃ D : Finset (Fin 4), D.card = 2 ∧
      (∀ c : Fin 2, (D.filter (fun j => alternating j = c)).card ≤ 1) ∧
      ¬ ∃ i : Fin 2, ∀ c : Fin 2, ∃ j : Fin 4, j ∉ D ∧ alternating j = c ∧ sites j = i := by
  rw [fail_iff]
  decide

/-- A second placement on the very same E has no successful colourings.
The individual 1/4 example therefore has **zero** worst success probability. -/
def skew (j : Fin 4) : Fin 2 := if j < 3 then 0 else 1
set_option maxRecDepth 100000 in
theorem worst_zero : windowWorst E 2 1 4 = 0 := by
  classical
  have all : ∀ w : Fin 4 → Fin 2, failAt skew w := by
    exact (by decide : ∀ w : Fin 4 → Fin 2, failAt skew w)
  have eq : windowBad E 2 1 4 (PAt skew) = univ :=
    eq_univ_of_forall fun w => (windowBad_spec _ _ _ _ _ _).2 ((failAt_iff skew w).2 (all w))
  have ne : E.Nonempty := ⟨0, by simp [E]⟩
  have spec := windowWorst_spec E ne 2 1 4 (by decide)
  have upper := spec.2 (show ((windowBad E 2 1 4 (PAt skew)).card : ℝ)/(2:ℝ)^4 ∈
    {q : ℝ | ∃ P', q = ((windowBad E 2 1 4 P').card : ℝ)/(2:ℝ)^4} from ⟨_, rfl⟩)
  rw [eq,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at upper
  obtain ⟨Q,hQ⟩ := spec.1
  have B : (windowBad E 2 1 4 Q).card ≤ 16 := by
    simpa using (windowBad E 2 1 4 Q).card_le_univ
  have BB : ((windowBad E 2 1 4 Q).card : ℝ) ≤ 16 := by exact_mod_cast B
  norm_num at upper hQ
  linarith
end Vale.WindowFour
#print axioms Vale.WindowFour.probabilities
#print axioms Vale.WindowFour.four16
#print axioms Vale.WindowFour.changing_site
#print axioms Vale.WindowFour.shared_budget_distinction

#print axioms Vale.WindowFour.worst_zero
