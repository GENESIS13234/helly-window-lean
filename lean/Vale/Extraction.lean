import Vale.Recombination
import Mathlib.Tactic.Linarith

/-!
The transversal property of Section 2 for one family of caps.
The ambient Helly property is used in its covering form for the tagged
caps. Traces and cardinality bounds refer to labels, not distinct points.
All masses and the approximation error are multiplied by N.
-/

namespace Vale

open Finset

/-- Given a subcover of at most n+1 tags, pick exactly one tag per
coordinate without losing the cover, provided every coordinate occurs. -/
private theorem bijectiveTags {α V : Type*} {n : ℕ} (E : Set V)
    (H : α → Fin (n + 1) → V → Prop) (K : α → Fin (n + 1) → Prop)
    (S : Finset (α × Fin (n + 1))) (size : S.card ≤ n + 1)
    (covers : ∀ x ∈ E, ∃ a ∈ S, H a.1 a.2 x)
    (allTags : ∀ i, ∃ a ∈ S, a.2 = i)
    (keep : ∀ a ∈ S, K a.1 a.2) :
    ∃ f : Fin (n + 1) → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x := by
  classical
  let tag : ↥S → Fin (n + 1) := fun a => a.val.2
  have onto : Function.Surjective tag := by
    intro j
    obtain ⟨a, ha, hj⟩ := allTags j
    exact ⟨⟨a, ha⟩, hj⟩
  have bij : Function.Bijective tag := by
    refine (Fintype.bijective_iff_surjective_and_card tag).mpr ⟨onto, le_antisymm ?_
      (Fintype.card_le_of_surjective tag onto)⟩
    rw [Fintype.card_coe, Fintype.card_fin]
    exact size
  let e := Equiv.ofBijective tag bij
  refine ⟨fun j => (e.symm j).val.1, ?_, ?_⟩
  · intro j
    have eq : (e.symm j).val.2 = j := e.apply_symm_apply j
    exact (congrArg (fun i => K (e.symm j).val.1 i) eq).mp
      (keep (e.symm j).val (e.symm j).property)
  · intro x hx
    obtain ⟨a, ha, hax⟩ := covers x hx
    refine ⟨e ⟨a, ha⟩, ?_⟩
    change H (e.symm (e ⟨a, ha⟩)).val.1 (e ⟨a, ha⟩) x
    rw [e.symm_apply_apply]
    exact hax

/-- The numerical assumptions of Sections 2 and 3 imply the margin
used for transversal extraction. The parameters b and γ are in units of
label counts and h = n + 1. -/
theorem extractionMargin {n N : ℕ} (b : Fin (n + 1) → ℝ) (γ : ℝ)
    (nonneg : 0 ≤ γ)
    (lower : ∀ j, (N : ℝ) / (2 * ((n : ℝ) + 1)) ≤ b j)
    (tiny : ((n : ℝ) + 1 + 2) ^ 2 * γ < (N : ℝ) / (4 * ((n : ℝ) + 1))) :
    ∀ j, (2 * (n : ℝ) + 1) * γ < b j := by
  intro j
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have d : 0 < 2 * ((n : ℝ) + 1) := by linarith
  have budget : (N : ℝ) / (4 * ((n : ℝ) + 1)) ≤ (N : ℝ) / (2 * ((n : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) d (by linarith)
  have step : (2 * (n : ℝ) + 1) * γ ≤ ((n : ℝ) + 1 + 2) ^ 2 * γ := by
    apply mul_le_mul_of_nonneg_right _ nonneg
    linarith [sq_nonneg (n : ℝ)]
  exact (step.trans_lt tiny).trans_le (budget.trans (lower j))

/-- Every covering subcollection contains a transversal. Only the common
approximation in this particular family and the small-subcover property
are used. For a missing coordinate, we pay at most n shared-core errors
and n+1 individual trace errors. -/
theorem extractTransversal {α V : Type*} {n N : ℕ} (E : Set V) (ne : E.Nonempty)
    (H : α → Fin (n + 1) → V → Prop) (p : Fin N → V) (hp : ∀ l, p l ∈ E)
    (T : α → Fin (n + 1) → Finset (Fin N))
    (trace : ∀ a j l, l ∈ T a j ↔ H a j (p l))
    (B : Fin (n + 1) → Finset (Fin N))
    (b : Fin (n + 1) → ℝ) (γ : ℝ) (nonneg : 0 ≤ γ)
    (total : ∑ j, b j = (N : ℝ))
    (margin : ∀ j, (2 * (n : ℝ) + 1) * γ < b j)
    (upper : ∀ a j, ((T a j).card : ℝ) ≤ b j + γ)
    (inner : ∀ a j, B j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B j).card : ℝ) ≤ γ)
    (small : ∀ K : α → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ S : Finset (α × Fin (n + 1)), S.card ≤ n + 1 ∧
        (∀ a ∈ S, K a.1 a.2) ∧ ∀ x ∈ E, ∃ a ∈ S, H a.1 a.2 x) :
    ∀ K : α → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x := by
  classical
  intro K cover
  obtain ⟨S, size, keep, covers⟩ := small K cover
  obtain ⟨x, hx⟩ := ne
  obtain ⟨a₀, _, _, _⟩ := cover x hx
  have base (j) : ((B j).card : ℝ) ≤ b j + γ :=
    (Nat.cast_le.mpr (card_le_card (inner a₀ j))).trans (upper a₀ j)
  have tags : ∀ i, ∃ a ∈ S, a.2 = i := by
    intro i
    by_contra miss
    let D (a : α × Fin (n + 1)) := T a.1 a.2 \ B a.2
    have union : univ ⊆ (univ.erase i).biUnion B ∪ S.biUnion D := by
      intro l _
      obtain ⟨a, ha, cap⟩ := covers (p l) (hp l)
      have hj : a.2 ≠ i := fun eq => miss ⟨a, ha, eq⟩
      by_cases h : l ∈ B a.2
      · exact mem_union_left _
          (mem_biUnion.mpr ⟨a.2, mem_erase.mpr ⟨hj, mem_univ _⟩, h⟩)
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨(trace _ _ _).mpr cap, h⟩⟩)
    have count := (card_le_card union).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin] at count
    have labelBound := Nat.cast_le (α := ℝ) |>.mpr count
    rw [Nat.cast_add] at labelBound
    have common : (((univ.erase i).biUnion B).card : ℝ) ≤ N + n * γ - b i := by
      calc
        _ ≤ ((∑ j ∈ univ.erase i, (B j).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr card_biUnion_le
        _ ≤ ∑ j ∈ univ.erase i, (b j + γ) := by
          rw [Nat.cast_sum]
          exact sum_le_sum fun j _ => base j
        _ = (N : ℝ) + n * γ - b i := by
          rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib, total, sum_const,
            card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
    have excess : ((S.biUnion D).card : ℝ) ≤ ((n : ℝ) + 1) * γ := by
      calc
        _ ≤ ((∑ a ∈ S, (D a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
        _ ≤ ∑ _a ∈ S, γ := by
          rw [Nat.cast_sum]
          exact sum_le_sum fun a _ => loss a.1 a.2
        _ = (S.card : ℝ) * γ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ nonneg
          rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
          exact Nat.cast_le.mpr size
    linarith only [labelBound, common, excess, margin i]
  exact bijectiveTags E H K S size covers tags keep

end Vale
