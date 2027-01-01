import Vale.Recombination
import Mathlib.Tactic.Linarith

/-!
The metric consequence in Section 3. Masses here are label counts.
For N > 0 multiply the manuscript's b, v and u by N.
-/

namespace Vale

open Finset

/-- Two transversals that agree away from one coordinate cover all labels
by their fixed choices, the intersection of their changed choices, and
their two possible exceptional sets. -/
private theorem labelPartitionBound {n N : ℕ} (i : Fin (n + 1))
    (A B : Fin (n + 1) → Finset (Fin N))
    (same : ∀ j, j ≠ i → A j = B j) :
    N ≤ ((univ.erase i).biUnion A).card + (A i ∩ B i).card +
      (univ \ univ.biUnion A).card + (univ \ univ.biUnion B).card := by
  let U := (univ.erase i).biUnion A
  let I := A i ∩ B i
  let X := univ \ univ.biUnion A
  let Y := univ \ univ.biUnion B
  have cover : univ ⊆ U ∪ I ∪ X ∪ Y := by
    intro x hx
    by_cases xu : x ∈ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ xu))
    by_cases xa : x ∈ univ.biUnion A
    · by_cases xb : x ∈ univ.biUnion B
      · apply mem_union_left
        apply mem_union_left
        apply mem_union_right
        apply mem_inter.mpr
        constructor
        · obtain ⟨j, hj, ha⟩ := mem_biUnion.mp xa
          by_cases he : j = i
          · exact he ▸ ha
          exact (xu (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨he, hj⟩, ha⟩)).elim
        · obtain ⟨j, hj, hb⟩ := mem_biUnion.mp xb
          by_cases he : j = i
          · exact he ▸ hb
          rw [← same j he] at hb
          exact (xu (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨he, hj⟩, hb⟩)).elim
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, xb⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx, xa⟩))
  have low := card_le_card cover
  rw [card_univ, Fintype.card_fin] at low
  exact low.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (Nat.le_refl _))) (Nat.le_refl _)))

/-- The common choices leave at least the required residual mass. -/
private theorem fixedUpper {n N : ℕ} (i : Fin (n + 1))
    (A : Fin (n + 1) → Finset (Fin N)) (b : Fin (n + 1) → ℝ) (v : ℝ)
    (total : ∑ j, b j = (N : ℝ)) (upper : ∀ j, ((A j).card : ℝ) ≤ b j + v) :
    (((univ.erase i).biUnion A).card : ℝ) ≤ (N : ℝ) + n * v - b i := by
  calc
    _ ≤ ((∑ j ∈ univ.erase i, (A j).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ j ∈ univ.erase i, (b j + v) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun j _ => upper j
    _ = (N : ℝ) + n * v - b i := by
      rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib, total, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- With h = n + 1, some two distinct row tags have assigned label sets
at the prescribed coordinate whose symmetric difference has size at most
2 h v + 4 u. Both the label set size N and the thresholds are arbitrary. -/
theorem metricPair {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (size : (n + 1) * n ^ n + (n + 1) ≤ L)
    (F : Fin L → Fin (n + 1) → Finset (Fin N)) (b : Fin (n + 1) → ℝ)
    (v u : ℝ) (total : ∑ j, b j = (N : ℝ))
    (upper : ∀ a j, ((F a j).card : ℝ) ≤ b j + v)
    (gap : ∀ f : Fin (n + 1) → Fin L, (∀ x ∈ E, ∃ j, H (f j) j x) →
      ((univ \ univ.biUnion (fun j => F (f j) j)).card : ℝ) ≤ u) :
    ∃ a b : Fin L, a ≠ b ∧ ((F a i \ F b i).card : ℝ) + ((F b i \ F a i).card : ℝ)
      ≤ 2 * ((n : ℝ) + 1) * v + 4 * u := by
  obtain ⟨f, g, hf, hg, hne, hsame⟩ := lemma5b i E H hd affine rows extractCover size
  refine ⟨f i, g i, hne, ?_⟩
  let A (j) := F (f j) j
  let B (j) := F (g j) j
  have same (j) (hj : j ≠ i) : A j = B j := congrArg (fun a => F a j) (hsame j hj).1
  have cov := Nat.cast_le (α := ℝ) |>.mpr (labelPartitionBound i A B same)
  simp only [Nat.cast_add] at cov
  have fixed := fixedUpper i A b v total (fun j => upper (f j) j)
  have ha := congrArg (fun k : ℕ => (k : ℝ)) (card_sdiff_add_card_inter (A i) (B i))
  have hb := congrArg (fun k : ℕ => (k : ℝ)) (card_sdiff_add_card_inter (B i) (A i))
  rw [Nat.cast_add] at ha
  rw [Nat.cast_add, inter_comm] at hb
  have ua : ((A i).card : ℝ) ≤ b i + v := upper (f i) i
  have ub : ((B i).card : ℝ) ≤ b i + v := upper (g i) i
  have ga : ((univ \ univ.biUnion A).card : ℝ) ≤ u := gap f hf
  have gb : ((univ \ univ.biUnion B).card : ℝ) ≤ u := gap g hg
  change ((A i \ B i).card : ℝ) + ((B i \ A i).card : ℝ) ≤ _
  linarith only [fixed, cov, ha, hb, ua, ub, ga, gb]

end Vale
