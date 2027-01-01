import UnitGraph
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def levelFamily (F : Finset (Finset α)) (w : Finset α → ℕ) (k : ℕ) :=
  F.filter (fun A => k < w A)

def weightedEdges (F : Finset (Finset α)) (w : Finset α → ℕ) : ℕ :=
  ∑ a, ∑ A ∈ edgeSources F a, min (w A) (w (insert a A))

theorem edgeSources_level (F : Finset (Finset α)) (w : Finset α → ℕ) (k : ℕ) (a : α) :
    edgeSources (levelFamily F w k) a =
      (edgeSources F a).filter (fun A => k < min (w A) (w (insert a A))) := by
  ext A
  simp [levelFamily,edgeSources,lt_min_iff]
  tauto

theorem sum_weight_range (K m : ℕ) (hm : m≤K) :
    ∑ k ∈ range K, (if k<m then 1 else 0 : ℕ) = m := by
  rw [←sum_filter]
  have he : (range K).filter (fun k => k<m) = range m := by
    ext k
    simp
    omega
  rw [he]
  simp

theorem sum_level_card (F : Finset (Finset α)) (w : Finset α → ℕ) (K : ℕ)
    (hw : ∀ A∈F, w A ≤ K) :
    ∑ k ∈ range K, (levelFamily F w k).card = ∑ A∈F, w A := by
  simp only [levelFamily,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun A hA => sum_weight_range K (w A) (hw A hA)

theorem weightedEdges_level_sum (F : Finset (Finset α)) (w : Finset α → ℕ) (K : ℕ)
    (hw : ∀ A∈F, w A≤K) : weightedEdges F w=∑ k∈range K, unitEdges (levelFamily F w k) := by
  unfold weightedEdges unitEdges
  simp only [edgeSources_level,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  symm
  exact sum_weight_range K _ ((min_le_left _ _).trans (hw A (mem_filter.mp hA).1))

/-- Weighted edge bound with weight of each edge the smaller endpoint weight. -/
theorem weightedEdges_bound (F : Finset (Finset α)) (w : Finset α → ℕ) (v : ℕ)
    (hv : F.vcDim≤v) : weightedEdges F w≤v*∑ A∈F,w A := by
  let K := F.sup w
  have hw (A : Finset α) (hA : A∈F) : w A≤K := le_sup hA
  rw [weightedEdges_level_sum F w K hw, ←sum_level_card F w K hw, mul_sum]
  apply sum_le_sum
  intro k _
  apply unitEdges_bound
  exact (vcDim_mono (filter_subset _ _)).trans hv

end
end Vale.CompanionPacking
