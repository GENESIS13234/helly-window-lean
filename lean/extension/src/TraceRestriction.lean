import FairProbability
import SharpGrowth
namespace Vale.CompanionSmall
open Finset Vale.CompanionPacking
noncomputable section
open scoped Classical

/-- Actual restriction to one common label subset, preserving all
original halfspace traces. -/
theorem restricted_trace_prob_lower {d n:ℕ} (P:Fin n→Vale.Companion.Point d)
    (S:Finset (Fin n)) (e:Fin S.card≃↥S) (B:ℝ) :
    fairProb (goodTrace (halfspaceFamily (fun i=>(P (e i).val))) B) ≤
      fairProb (goodRestricted (halfspaceFamily P) S B) := by
  classical
  let Q (i:Fin S.card) := P (e i).val
  let G := goodTrace (halfspaceFamily Q) B
  change fairProb G≤_
  rw [←fair_prob_reindex e G]
  apply fair_prob_mono
  intro w hw T hT
  let f:Fin S.card→Fin n := fun i=>(e i).val
  let U := pull f T
  have hU : U∈halfspaceFamily Q :=
    halfspace_pull P f (mem_image_of_mem (pull f) hT)
  have h := hw U hU
  have im : U.image e = (univ:Finset ↥S).filter (fun j=>j.val∈T) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hj
      let i := e.symm j
      have he : e i=j := e.apply_symm_apply j
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
      change (e i).val∈T
      rw [he]
      exact (mem_filter.mp hj).2
  rw [←im,sum_image e.injective.injOn]
  exact h

end
end Vale.CompanionSmall
