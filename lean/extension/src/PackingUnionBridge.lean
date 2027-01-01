import PackingMetric
import Vale.WindowUpper

namespace Vale.CompanionPacking
open Finset
noncomputable section
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A union over any finite set of at most h actual halfspace traces belongs
to the h-component padded family. -/
theorem biUnion_mem_unionFamily {N h : ℕ} (P : Fin N → V)
    (U : Finset (Finset (Fin N))) (hs : U ⊆ halfspaceFamily P) (hc : U.card ≤ h) :
    U.biUnion id ∈ unionFamily P h := by
  classical
  let e : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card ↥U = U.card)).symm
  let f (i : Fin h) : Finset (Fin N) :=
    if hi : i.val < U.card then (e ⟨i.val,hi⟩).val else ∅
  apply (mem_unionFamily P _).mpr
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split
    · exact hs (e _).property
    · exact empty_halfspace P
  · ext j
    simp only [mem_biUnion,mem_univ,true_and,id_eq]
    constructor
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      · exact ⟨(e _).val,(e _).property,hi⟩
      · simp at hi
    · rintro ⟨A,hA,hj⟩
      let i := e.symm ⟨A,hA⟩
      refine ⟨Fin.castLE hc i,?_⟩
      have hi : (Fin.castLE hc i).val < U.card := i.isLt
      unfold f
      rw [dif_pos hi]
      change j ∈ (e i).val
      simpa [i] using hj

theorem capTrace_mem_halfspaceFamily {E : Set V} {N : ℕ}
    (P : Fin N → ↥E) (q : Vale.WindowUpper.Cap V) :
    Vale.WindowUpper.capTrace P q ∈ halfspaceFamily (fun j => (P j).val) := by
  apply (mem_halfspaceFamily _ _).mpr
  exact ⟨q.1,q.2,fun j => Vale.WindowUpper.mem_capTrace P q j⟩

theorem capUnion_mem_unionFamily {E : Set V} {N h : ℕ}
    (P : Fin N → ↥E) (U : Finset (Vale.WindowUpper.Cap V)) (hU : U.card ≤ h) :
    U.biUnion (Vale.WindowUpper.capTrace P) ∈ unionFamily (fun j => (P j).val) h := by
  let T := U.image (Vale.WindowUpper.capTrace P)
  have hT : T ⊆ halfspaceFamily (fun j => (P j).val) := by
    intro A hA
    obtain ⟨q,_,rfl⟩ := mem_image.mp hA
    exact capTrace_mem_halfspaceFamily P q
  have sz : T.card ≤ h := card_image_le.trans hU
  have he : T.biUnion id = U.biUnion (Vale.WindowUpper.capTrace P) := by
    ext j
    simp [T, and_left_comm, and_comm, exists_and_left]
  rw [←he]
  exact biUnion_mem_unionFamily _ _ hT sz

end
end Vale.CompanionPacking
