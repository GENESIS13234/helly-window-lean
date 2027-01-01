import PairAllocationCount
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Actual finite fiber of color words having a specified allocation. -/
def allocationFiber {I C J:Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq J]
    (g:C→J) (a:I→J) : Finset (I→C) :=
  univ.filter (fun w=> (fun i=>g (w i))=a)

noncomputable def allocationWeight {I C J:Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq J] (g:C→J) (a:I→J) : ℝ :=
  ((allocationFiber g a).card:ℝ)/Fintype.card (I→C)

theorem allocation_partition_count {I C J:Type*} [Fintype I] [Fintype C] [Fintype J]
    [DecidableEq I] [DecidableEq J] (g:C→J) (G:Finset (I→C)) :
    (∑ a:I→J,(G∩allocationFiber g a).card)=G.card := by
  classical
  let S (a:I→J) := G∩allocationFiber g a
  have hd : (↑(univ:Finset (I→J)):Set (I→J)).PairwiseDisjoint S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [disjoint_left]
    intro i hi hj
    have hi' := (mem_filter.mp (mem_inter.mp hi).2).2
    have hj' := (mem_filter.mp (mem_inter.mp hj).2).2
    exact hab (hi'.symm.trans hj')
  have hu : univ.biUnion S=G := by
    ext i
    simp [S,allocationFiber]
  rw [← card_biUnion hd,hu]

theorem allocation_weights_nonneg {I C J:Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq J] (g:C→J) (a:I→J) :
    0≤allocationWeight g a := by unfold allocationWeight;positivity

theorem allocation_weights_sum {I C J:Type*} [Fintype I] [Fintype C] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty C] (g:C→J) :
    ∑ a:I→J,allocationWeight g a=1 := by
  classical
  unfold allocationWeight
  rw [← sum_div,← Nat.cast_sum]
  have h := allocation_partition_count g (univ:Finset (I→C))
  simp only [univ_inter,card_univ] at h
  rw [h,div_self (by positivity : (Fintype.card (I→C):ℝ)≠0)]

/-- For any actual global success words, if the conditional count in all
nonexceptional allocation fibers is ≤z times its full fiber size, then
the unconditional success probability is ≤z plus mass of exceptional
allocations. Empty fibers cause no division and excluded allocations
are permitted. -/
theorem allocation_success_bound {I C J:Type*}
    [Fintype I] [Fintype C] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty C]
    (g:C→J) (G:Finset (I→C)) (bad:Finset (I→J)) (z:ℝ) (hz:0≤z)
    (h : ∀ a∉bad, ((G∩allocationFiber g a).card:ℝ)≤z*(allocationFiber g a).card) :
    (G.card:ℝ)/Fintype.card (I→C) ≤ z+∑ a∈bad,allocationWeight g a := by
  classical
  let N : ℝ := Fintype.card (I→C)
  have hN:0<N := by dsimp [N];positivity
  have hpoint (a:I→J): ((G∩allocationFiber g a).card:ℝ)/N≤
      z*allocationWeight g a + (if a∈bad then allocationWeight g a else 0) := by
    by_cases ha:a∈bad
    · have hc : ((G∩allocationFiber g a).card:ℝ)≤(allocationFiber g a).card := by
        exact_mod_cast card_le_card inter_subset_right
      rw [if_pos ha]
      have hl := div_le_div_of_nonneg_right hc hN.le
      change ((G∩allocationFiber g a).card:ℝ)/N≤allocationWeight g a at hl
      linarith [mul_nonneg hz (allocation_weights_nonneg g a)]
    · rw [if_neg ha,add_zero]
      have hh := div_le_div_of_nonneg_right (h a ha) hN.le
      simpa [allocationWeight,N,mul_div_assoc] using hh
  have hsum := sum_le_sum (fun a (_:a∈(univ:Finset (I→J)))=>hpoint a)
  rw [← sum_div,← Nat.cast_sum,allocation_partition_count g G,sum_add_distrib,←mul_sum,
    allocation_weights_sum g,mul_one,←sum_filter] at hsum
  simp at hsum
  exact hsum
end
end Vale.CompanionSmall
