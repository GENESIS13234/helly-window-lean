import HalfspaceGrowth

namespace Vale.CompanionPacking
open Finset
noncomputable section
open scoped Classical

theorem separation_eq_sdiff {N : ℕ} (A B : Finset (Fin N)) :
    separation A B = (A \ B) ∪ (B \ A) := by
  ext j
  simp [separation]
  tauto

theorem separation_zero_iff {N : ℕ} (A B : Finset (Fin N)) :
    (separation A B).card = 0 ↔ A = B := by
  constructor
  · intro hz
    ext j
    by_contra hn
    have hj : j ∈ separation A B := mem_filter.mpr ⟨mem_univ _, hn⟩
    exact (card_pos.mpr ⟨j,hj⟩).ne' hz
  · rintro rfl
    simp [separation]

theorem separation_triangle {N : ℕ} (A B C : Finset (Fin N)) :
    (separation A C).card ≤ (separation A B).card + (separation B C).card := by
  have hsub : separation A C ⊆ separation A B ∪ separation B C := by
    intro j hj
    simp [separation] at hj ⊢
    tauto
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Successive representatives at dyadic net radii are at distance at most
3 times the finer radius; no choices of nearest representatives needed. -/
theorem representatives_pair {N : ℕ} (A B C : Finset (Fin N)) (δ : ℝ)
    (hB : ((separation A B).card : ℝ) ≤ 2*δ*N)
    (hC : ((separation A C).card : ℝ) ≤ δ*N) :
    ((separation B C).card : ℝ) ≤ 3*δ*N := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (separation_triangle B A C)
  rw [Nat.cast_add,separation_comm B A] at h
  linarith

/-- A radius strictly less than one label forces the chosen trace to be exact. -/
theorem representative_exact {N : ℕ} (A B : Finset (Fin N)) (δ : ℝ)
    (hAB : ((separation A B).card : ℝ) ≤ δ*N) (hδ : δ*N < 1) :
    A = B := by
  have h := hAB.trans_lt hδ
  have hz : (separation A B).card < 1 := by exact_mod_cast h
  exact (separation_zero_iff A B).mp (by omega)

end
end Vale.CompanionPacking
