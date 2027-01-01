import Packing

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

def splitZero {N : ℕ} (F : Finset (Finset (Fin N))) (j : Fin N) : ℕ :=
  (F.filter (fun A => j ∉ A)).card

def splitOne {N : ℕ} (F : Finset (Finset (Fin N))) (j : Fin N) : ℕ :=
  (F.filter (fun A => j ∈ A)).card

theorem split_total {N : ℕ} (F : Finset (Finset (Fin N))) (j : Fin N) :
    splitZero F j + splitOne F j = F.card := by
  unfold splitZero splitOne
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not _

/-- Ordered pairs disagreeing at one coordinate form two disjoint rectangles. -/
theorem split_pair_count {N : ℕ} (F : Finset (Finset (Fin N))) (j : Fin N) :
    ((F ×ˢ F).filter (fun z => ¬ (j ∈ z.1 ↔ j ∈ z.2))).card =
      2 * splitZero F j * splitOne F j := by
  classical
  let Z := F.filter (fun A => j ∉ A)
  let O := F.filter (fun A => j ∈ A)
  have he : (F ×ˢ F).filter (fun z => ¬ (j ∈ z.1 ↔ j ∈ z.2)) =
      (Z ×ˢ O) ∪ (O ×ˢ Z) := by
    ext z
    simp [Z,O]
    tauto
  have hdis : Disjoint (Z ×ˢ O) (O ×ˢ Z) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp [Z,O] at h1 h2
    tauto
  rw [he, card_union_of_disjoint hdis, card_product,card_product]
  change Z.card*O.card+O.card*Z.card=2*Z.card*O.card
  ring

theorem sum_split_pair_count {N : ℕ} (F : Finset (Finset (Fin N))) :
    ∑ j : Fin N, 2 * splitZero F j * splitOne F j =
      ∑ Z ∈ F ×ˢ F, (separation Z.1 Z.2).card := by
  classical
  simp only [← split_pair_count]
  simp only [card_filter, separation]
  rw [sum_comm]

/-- The expected edge weight in one split of a nonempty fiber is at least
δ(b−1)/2; unnormalized form avoids division by number of labels. -/
theorem split_minimum_sum {N : ℕ} (F : Finset (Finset (Fin N))) (δ : ℝ)
    (hδ : 0 ≤ δ) (hne : F.Nonempty)
    (sep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → δ * N ≤ (separation A B).card) :
    δ*(N:ℝ)*((F.card:ℝ)-1)/2 ≤
      ∑ j : Fin N, ((min (splitZero F j) (splitOne F j) : ℕ):ℝ) := by
  classical
  have hF : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  let M := (F.card:ℝ)
  have per (A : Finset (Fin N)) (hA : A ∈ F) :
      δ*(N:ℝ)*(M-1) ≤ ∑ B ∈ F, ((separation A B).card:ℝ) := by
    have hm : ((F.erase A).card:ℝ)= M-1 := by
      dsimp [M]
      rw [card_erase_of_mem hA, Nat.cast_sub (card_pos.mpr hne)]
      norm_num
    calc
      _ = ∑ _B ∈ F.erase A, δ*(N:ℝ) := by simp [hm]; ring
      _ ≤ ∑ B ∈ F.erase A, ((separation A B).card:ℝ) := by
        apply sum_le_sum
        intro B hB
        exact sep A hA B (mem_erase.mp hB).2 (Ne.symm (mem_erase.mp hB).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  have hpairs : M*(δ*(N:ℝ)*(M-1)) ≤ ∑ Z ∈ F ×ˢ F, ((separation Z.1 Z.2).card:ℝ) := by
    rw [sum_product]
    calc
      _ = ∑ _A ∈ F, δ*(N:ℝ)*(M-1) := by simp [M]
      _ ≤ _ := sum_le_sum per
  have hsum := congrArg (fun z : ℕ => (z:ℝ)) (sum_split_pair_count F)
  push_cast at hsum
  rw [←hsum] at hpairs
  have upper : ∑ j : Fin N, (2*(splitZero F j:ℝ)*splitOne F j) ≤
      2*M*(∑ j : Fin N, ((min (splitZero F j) (splitOne F j):ℕ):ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have ht := congrArg (fun k : ℕ => (k:ℝ)) (split_total F j)
    push_cast at ht
    change (splitZero F j:ℝ)+(splitOne F j:ℝ)=M at ht
    by_cases hc : splitZero F j ≤ splitOne F j
    · rw [min_eq_left hc]
      nlinarith [mul_nonneg (show 0≤(splitZero F j:ℝ) by positivity) (show 0≤(splitZero F j:ℝ) by positivity)]
    · rw [min_eq_right (le_of_not_ge hc)]
      nlinarith [mul_nonneg (show 0≤(splitOne F j:ℝ) by positivity) (show 0≤(splitOne F j:ℝ) by positivity)]
  have hc := hpairs.trans upper
  apply (le_of_mul_le_mul_left _ hF)
  change M*(δ*(N:ℝ)*(↑F.card-1)/2) ≤ M*_
  change M*(δ*(N:ℝ)*(↑F.card-1)) ≤ _ at hc
  linarith
end
end Vale.CompanionPacking
