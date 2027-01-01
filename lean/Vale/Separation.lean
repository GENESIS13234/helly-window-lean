import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Packing and product nets in the metric consequence of Lemma 5 and in
Lemma 7. Distances are unnormalized symmetric-difference counts. A
centre is always an actual input row, even if several rows coincide.
-/

namespace Vale

private def gapCount {N : ℕ} (A B : Finset (Fin N)) : ℝ :=
  ((A \ B).card : ℝ) + ((B \ A).card : ℝ)

private theorem gapCount_self {N : ℕ} (A : Finset (Fin N)) :
    gapCount A A = 0 := by simp [gapCount]

private theorem gapCount_comm {N : ℕ} (A B : Finset (Fin N)) :
    gapCount A B = gapCount B A := by
  unfold gapCount
  exact add_comm _ _

private theorem gapCount_triangle {N : ℕ} (A B C : Finset (Fin N)) :
    gapCount A C ≤ gapCount A B + gapCount C B := by
  have bound (X Y Z : Finset (Fin N)) :
      ((X \ Z).card : ℝ) ≤ ((X \ Y).card : ℝ) + ((Y \ Z).card : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    obtain ⟨hX, hZ⟩ := Finset.mem_sdiff.mp hx
    by_cases hY : x ∈ Y
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hY, hZ⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hX, hY⟩))
  unfold gapCount
  linarith only [bound A B C, bound C B A]

/-- A coordinate with no separated L-tuple can be coded by L values.
Rows with the same code are at distance at most twice the radius. -/
private theorem codeColumn {L M N : ℕ} (B : Fin M → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R)
    (avoid : ¬ ∃ f : Fin L → Fin M, Function.Injective f ∧
      ∀ a b, a ≠ b → R < gapCount (B (f a)) (B (f b))) :
    ∃ code : Fin M → Fin L, ∀ a b, code a = code b → gapCount (B a) (B b) ≤ 2 * R := by
  classical
  let ok (s : Finset (Fin M)) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R < gapCount (B a) (B b)
  let pool := Finset.univ.filter ok
  have nonempty : pool.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [ok]
  obtain ⟨s, hs, maximal⟩ := Finset.exists_max_image pool Finset.card nonempty
  have pack := (Finset.mem_filter.mp hs).2
  have small : s.card < L := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin L) ≤ Fintype.card ↥s by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact h)
    have inj : Function.Injective (fun a => (e a).val) := by
      intro a b hab
      exact e.injective (Subtype.ext hab)
    exact avoid ⟨_, inj, fun a b ne => pack _ (e a).property _ (e b).property
      (fun eq => ne (inj eq))⟩
  have near (x : Fin M) : ∃ c : ↥s, gapCount (B x) (B c.val) ≤ R := by
    by_contra hn
    have sep (y : Fin M) (hy : y ∈ s) : R < gapCount (B x) (B y) :=
      lt_of_not_ge (fun le => hn ⟨⟨y, hy⟩, le⟩)
    have hx : x ∉ s := by
      intro hx
      exact hn ⟨⟨x, hx⟩, by simpa only [gapCount_self] using hR⟩
    have ins : insert x s ∈ pool := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with rfl | has
      · rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (ne rfl).elim
        · exact sep b hbs
      · rcases Finset.mem_insert.mp hb with rfl | hbs
        · rw [gapCount_comm]
          exact sep a has
        · exact pack a has b hbs ne
    have this := maximal _ ins
    rw [Finset.card_insert_of_notMem hx] at this
    omega
  let centre (x : Fin M) := (near x).choose
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin L) by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact small.le)
  refine ⟨fun x => enc (centre x), ?_⟩
  intro a b he
  have same : centre a = centre b := enc.injective he
  have close (x : Fin M) : gapCount (B x) (B (centre x).val) ≤ R := (near x).choose_spec
  refine (gapCount_triangle (B a) (B (centre a).val) (B b)).trans ?_
  have cb := close b
  rw [← same] at cb
  rw [two_mul]
  exact add_le_add (close a) cb


private theorem productCells {n L M N : ℕ} (B : Fin M → Fin (n+1) → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R)
    (avoid : ¬ ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < gapCount (B (f a) i) (B (f b) i)) :
    ∃ key : Fin M → (Fin (n+1) → Fin L),
      ∀ a b, key a = key b → ∀ j, gapCount (B a j) (B b j) ≤ 2 * R := by
  have codes (i : Fin (n+1)) :=
    codeColumn (L := L) (fun a => B a i) R hR
      (fun ⟨f, hf, sep⟩ => avoid ⟨i, f, hf, sep⟩)
  refine ⟨fun a j => (codes j).choose a, ?_⟩
  intro a b same j
  exact (codes j).choose_spec a b (congrFun same j)

/-- The separated-coordinate step of Lemma 7. Any family of more than
L^(n+1) rows separated by more than 2R in maximum coordinate distance
has an L-row subfamily separated by more than R in one coordinate. -/
theorem separatedColumn {n L M N : ℕ} (B : Fin M → Fin (n+1) → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R) (size : L^(n+1) < M)
    (far : ∀ a b, a ≠ b → ∃ j, 2*R < ((B a j \ B b j).card : ℝ) +
      ((B b j \ B a j).card : ℝ)) :
    ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < ((B (f a) i \ B (f b) i).card : ℝ) +
        ((B (f b) i \ B (f a) i).card : ℝ) := by
  by_contra avoid
  obtain ⟨key, close⟩ := productCells B R hR (L := L) avoid
  obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using size)
  obtain ⟨j, hj⟩ := far a b ne
  exact (close a b eq j).not_gt hj

/-- The product net after Lemma 5. Choose one input row in each occupied
product cell. No arbitrary Cartesian combination of rows is needed. -/
theorem productNet {n L M N : ℕ} (B : Fin M → Fin (n+1) → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R)
    (avoid : ¬ ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < ((B (f a) i \ B (f b) i).card : ℝ) +
        ((B (f b) i \ B (f a) i).card : ℝ)) :
    ∃ s : Finset (Fin M), s.card ≤ L^(n+1) ∧
      ∀ a, ∃ b ∈ s, ∀ j, ((B a j \ B b j).card : ℝ) +
        ((B b j \ B a j).card : ℝ) ≤ 2*R := by
  classical
  obtain ⟨key, close⟩ := productCells B R hR (L := L) avoid
  let K := Finset.univ.image key
  have rep (k : ↥K) : ∃ a, key a = k.val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp k.property
    exact ⟨a, ha⟩
  let f (k : ↥K) := (rep k).choose
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ, Fintype.card_coe]
    simpa only [Fintype.card_fun, Fintype.card_fin] using K.card_le_univ
  · intro a
    let k : ↥K := ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ _)⟩
    refine ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩
    exact close a (f k) (rep k).choose_spec.symm

end Vale
