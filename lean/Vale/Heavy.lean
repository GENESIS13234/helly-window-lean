import Vale.Tests

/-!
Removing large effective traces at a node. The tests are fixed for all
tuples of the node. We use raw label counts and write h = n+1.
-/
namespace Vale
open Finset

/-- The part outside the disjoint cores has size at most h times the scale. -/
theorem gapSize {n N : ℕ} (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (total : ∑ i, b i = (N : ℝ))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lb : ∀ i, b i - W ≤ ((B i).card : ℝ)) :
    ((univ \ univ.biUnion B).card : ℝ) ≤ ((n : ℝ)+1)*W := by
  have dis : (↑(univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint B :=
    fun a _ d _ ne => sep a d ne
  have sumlb := sum_le_sum (s := univ) (fun i _ => lb i)
  rw [sum_sub_distrib, total, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Nat.cast_sum, ← card_biUnion dis] at sumlb
  have add := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion B))
  rw [card_univ, Fintype.card_fin] at add
  have hadd := congrArg Nat.cast (α := ℕ) (β := ℝ) add
  rw [Nat.cast_add] at hadd
  linarith only [sumlb,hadd]

/-- Every tuple whose effective trace is too large is detected by a menu
of at most hC fixed tests. This includes the case of an empty gap.
The inner approximation hypothesis is Lemma 4 at error 1/(2hQ). -/
theorem heavyMenu {n N C : ℕ} {α : Type*}
    (T : α → Fin (n+1) → Finset (Fin N)) (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W Q δ : ℝ) (hq : 0 < Q) (scale : Q * δ = W)
    (total : ∑ j, b j = (N : ℝ))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (low : ∀ i, b i - W ≤ ((B i).card : ℝ))
    (inside : ∀ t j, B j ⊆ T t j)
    (one : 1 ≤ C)
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧
        2 * ((n : ℝ)+1) * Q * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ tests : Finset (Fin (n+1) × Finset (Fin N)), tests.card ≤ (n+1)*C ∧
      (∀ z ∈ tests, b z.1 + δ / 2 ≤ (z.2.card : ℝ)) ∧
      ∀ t, (∀ z ∈ tests, ¬ z.2 ⊆ T t z.1) → ∀ j,
        ((B j ∪ (T t j ∩ (univ \ univ.biUnion B))).card : ℝ) ≤ b j + δ := by
  classical
  let U := (univ : Finset (Fin N)) \ univ.biUnion B
  have aux : ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧
        2 * ((n : ℝ)+1) * Q * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card := by
    by_cases hu : U.Nonempty
    · exact approx U hu
    · refine ⟨{∅},by simpa using one,fun t j => ⟨∅,mem_singleton_self _,empty_subset _,?_⟩⟩
      simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨lib,sz,wit⟩ := aux
  let add (j : Fin (n+1)) (X : Finset (Fin N)) := (j, B j ∪ X)
  let m := univ.biUnion (fun j => lib.image (add j))
  let menu := m.filter (fun z => b z.1 + δ / 2 ≤ (z.2.card : ℝ))
  have num : m.card ≤ (n+1)*C := by
    have h := card_biUnion_le_card_mul univ (fun j => lib.image (add j)) C
      (fun _ _ => card_image_le.trans sz)
    simpa only [m, card_univ, Fintype.card_fin] using h
  refine ⟨menu, (card_filter_le _ _).trans num, fun z hz => (mem_filter.mp hz).2, ?_⟩
  intro t miss j
  obtain ⟨X,hX,sub,err⟩ := wit t j
  have cost : ((T t j ∩ U).card : ℝ) - X.card ≤ δ / 2 := by
    have bound : (U.card : ℝ) ≤ ((n : ℝ)+1)*W := gapSize B b W total disj low
    apply le_of_mul_le_mul_left _ (show 0 < 2*((n : ℝ)+1)*Q by positivity)
    rw [← scale] at bound
    linarith only [err,bound]
  have dj : Disjoint (B j) (T t j ∩ U) := by
    apply disjoint_left.mpr
    intro x hx ht
    exact (mem_sdiff.mp (mem_inter.mp ht).2).2 (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
  have light : ((B j ∪ X).card : ℝ) < b j + δ/2 := by
    apply lt_of_not_ge
    intro large
    have listed : add j X ∈ m := mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image.mpr ⟨X,hX,rfl⟩⟩
    exact miss (add j X) (mem_filter.mpr ⟨listed,large⟩)
      (union_subset (inside t j) (fun _ hx => (mem_inter.mp (sub hx)).1))
  rw [card_union_of_disjoint (Disjoint.mono_right sub dj), Nat.cast_add] at light
  change ((B j ∪ (T t j ∩ U)).card : ℝ) ≤ _
  rw [card_union_of_disjoint dj, Nat.cast_add]
  linarith only [light,cost]

end Vale
