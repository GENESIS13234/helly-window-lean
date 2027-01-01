import Vale.NonShatter
import Vale.Count

/-!
Lemma 5 of *The sharp transition window for random Tverberg partitions
with fixed tolerance*. Coordinates and row tags are zero-based. Put
h = n + 1. No assumptions are made on the thresholds or the domain.

The extraction hypothesis below is precisely the property of a family
after the reduction in Section 2. Only the designated column must be
representable by strict affine inequalities on the domain.
-/

namespace Vale

/-- Part (a), for any subset of exactly h row tags. -/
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
  classical
  let e : ↥S ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])
  let g (a : Fin L) := Classical.choose (affine a)
  let b (a : Fin L) := Classical.choose (Classical.choose_spec (affine a))
  have rep (a : Fin L) (x : V) (hx : x ∈ E) : H a i x ↔ b a < g a x :=
    Classical.choose_spec (Classical.choose_spec (affine a)) x hx
  obtain ⟨p, missing⟩ := noShatter hd (fun k => g (e.symm k).val) (fun k => b (e.symm k).val)
  -- A true bit keeps the other caps. A false bit keeps only the i-cap.
  let K (a : Fin L) (j : Fin (n + 1)) := ∃ ha : a ∈ S, j ≠ i ↔ p (e ⟨a, ha⟩)
  have covers : ∀ x ∈ E, ∃ a j, K a j ∧ H a j x := by
    intro x hx
    by_contra miss
    apply missing x
    intro k
    rw [← rep _ _ hx]
    let a := e.symm k
    have ek : e a = k := e.apply_symm_apply k
    constructor
    · intro hi
      by_contra hp
      refine miss ⟨a.val, i, ⟨a.property, ?_⟩, hi⟩
      change i ≠ i ↔ p (e a)
      rw [ek]
      exact iff_of_false (fun ne => ne rfl) hp
    · intro hp
      obtain ⟨j, hj⟩ := rows a.val x hx
      by_cases hji : j = i
      · subst j
        exact hj
      · refine (miss ⟨a.val, j, ⟨a.property, ?_⟩, hj⟩).elim
        change j ≠ i ↔ p (e a)
        rw [ek]
        exact iff_of_true hji hp
  obtain ⟨f, hf, hcov⟩ := extractCover K covers
  refine ⟨f, fun j => (hf j).choose, ?_, hcov⟩
  intro j hj heq
  have hjk := hf j
  rw [heq] at hjk
  obtain ⟨_, h₁⟩ := hjk
  obtain ⟨_, h₂⟩ := hf i
  exact h₂.mpr (h₁.mp hj) rfl

/-- Part (b), including the requirement that neither new tag occurs
among the shared choices. For h = 1 the lower bound is 2 since 0^0 = 1. -/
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
  let Rows := {S : Finset (Fin L) // S.card = n + 1}
  have w (S : Rows) := lemma5a i E H hd affine rows extractCover S.val S.property
  let f (S : Rows) := Classical.choose (w S)
  have hs (S : Rows) (j) : f S j ∈ S.val := (Classical.choose_spec (w S)).1 j
  have hdif (S : Rows) (j) (hj : j ≠ i) : f S j ≠ f S i :=
    (Classical.choose_spec (w S)).2.1 j hj
  obtain ⟨S, T, ne, eq⟩ := pigeonSwitch f i hs hdif (by omega)
  refine ⟨f S, f T, (Classical.choose_spec (w S)).2.2, (Classical.choose_spec (w T)).2.2,
    ne, ?_⟩
  intro j hj
  exact ⟨eq j hj, hdif S j hj, fun e => hdif T j hj ((eq j hj).symm.trans e)⟩

end Vale
