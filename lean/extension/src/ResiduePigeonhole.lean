import RandomGridOccupancy
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- A finite fiber of maximal cardinality has cardinality at least the
average, in a form avoiding integer-rounding losses. -/
theorem largest_fiber_bound {A B:Type*} [Fintype A] [Fintype B] [Nonempty B]
    (s:Finset A) (f:A→B) :
    ∃ b:B, (s.card:ℝ)≤(Fintype.card B:ℝ)*((s.filter (fun a=>f a=b)).card:ℝ) := by
  classical
  let F (b:B) := s.filter (fun a=>f a=b)
  obtain ⟨b,_,hb⟩ := (univ:Finset B).exists_max_image (fun b=> (F b).card) univ_nonempty
  refine ⟨b,?_⟩
  have hd : (↑(univ:Finset B):Set B).PairwiseDisjoint F := by
    intro a _ b hab hne
    change Disjoint (F a) (F b)
    rw [disjoint_left]
    intro i hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hu : univ.biUnion F=s := by
    ext a
    simp [F]
  have hsum : ∑ b,(F b).card=s.card := by rw [← card_biUnion hd,hu]
  have hle : ∑ b,(F b).card≤Fintype.card B*(F b).card := by
    calc
      _ ≤ ∑ _i:B,(F b).card := sum_le_sum (fun i hi=>hb i hi)
      _ = _ := by simp
  rw [hsum] at hle
  exact_mod_cast hle

end
end Vale.CompanionSmall
