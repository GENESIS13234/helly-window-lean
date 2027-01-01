import BiasedDigitLaw
import CompanionBiasedLaw
namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionPacking Vale.CompanionBiased
open scoped Classical
noncomputable section

theorem biased_prob_true {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) :
    biasedProb p (fun _w:I→Bool=>True)=1 := by
  simp [biasedProb,iid_total]

theorem biased_prob_nonnegative {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ)
    (hp:0≤p) (hp1:p≤1) (G:(I→Bool)→Prop) : 0≤biasedProb p G := by
  unfold biasedProb
  apply sum_nonneg
  intro w _
  split
  · unfold iid coin
    exact prod_nonneg (fun i _=>by split <;> linarith)
  · exact le_rfl

theorem biased_prob_subset_marginal {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I)
    (p:ℝ) (G:(↥S→Bool)→Prop) :
    biasedProb p (fun w:I→Bool=>G (fun j:↥S=>w j.val))=biasedProb p G := by
  have H := iid_marginal S p (fun x=>if G x then (1:ℝ) else 0)
  unfold biasedProb
  convert H using 1
  · apply sum_congr rfl
    intro w _
    by_cases h:G (fun j:↥S=>w j.val) <;> simp [h]
  · apply sum_congr rfl
    intro w _
    by_cases h:G w <;> simp [h]

theorem biased_prob_reindex {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e:I≃J) (p:ℝ) (G:(I→Bool)→Prop) :
    biasedProb p (fun w:J→Bool=>G (w∘e))=biasedProb p G := by
  have H := iid_reindex e p (fun x=>if G x then (1:ℝ) else 0)
  unfold biasedProb
  convert H using 1
  · apply sum_congr rfl
    intro w _
    by_cases h:G (w∘e) <;> simp [h]
  · apply sum_congr rfl
    intro w _
    by_cases h:G w <;> simp [h]

def goodBiasedRestricted {I:Type*} [Fintype I] [DecidableEq I] (F:Finset (Finset I))
    (S:Finset I) (p B:ℝ) (w:↥S→Bool) : Prop :=
  ∀ T∈F, |∑ i∈(univ:Finset ↥S).filter (fun i=>i.val∈T),zcoin p (w i)|≤B

theorem biased_restricted_probability_eq_full {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset (Finset I)) (S:Finset I) (p B:ℝ) :
    biasedProb p (goodBiasedRestricted F S p B)=
      biasedProb p (fun w:I→Bool=>∀ T∈F, |∑ i∈T∩S,zcoin p (w i)|≤B) := by
  rw [←biased_prob_subset_marginal S p]
  have he (w:I→Bool) :
      goodBiasedRestricted F S p B (fun j:↥S=>w j.val) ↔
      ∀ T∈F, |∑ i∈T∩S,zcoin p (w i)|≤B := by
    unfold goodBiasedRestricted
    have eq (T:Finset I) :
        ∑ i∈(univ:Finset ↥S).filter (fun i=>i.val∈T),zcoin p (w i.val) =
          ∑ i∈T∩S,zcoin p (w i) := by
      let U := (univ:Finset ↥S).filter (fun i=>i.val∈T)
      have im : U.image Subtype.val=T∩S := by
        ext i
        constructor
        · intro hi
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact mem_inter.mpr ⟨(mem_filter.mp hj).2,j.property⟩
        · intro hi
          let j:↥S := ⟨i,(mem_inter.mp hi).2⟩
          exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).1⟩,rfl⟩
      rw [←im,sum_image Subtype.val_injective.injOn]
    simp_rw [eq]
  unfold biasedProb
  apply sum_congr rfl
  intro w _
  by_cases h:goodBiasedRestricted F S p B (fun j:↥S=>w j.val)
  · rw [if_pos h,if_pos ((he w).mp h)]
  · rw [if_neg h,if_neg (fun H=>h ((he w).mpr H))]

theorem biased_restricted_trace_prob_lower {d n:ℕ} (P:Fin n→Vale.Companion.Point d)
    (S:Finset (Fin n)) (e:Fin S.card≃↥S) (p B:ℝ) (hp:0≤p) (hp1:p≤1) :
    biasedProb p (goodBiasedTrace (halfspaceFamily (fun i=>(P (e i).val))) p B) ≤
      biasedProb p (goodBiasedRestricted (halfspaceFamily P) S p B) := by
  classical
  let Q (i:Fin S.card) := P (e i).val
  let G := goodBiasedTrace (halfspaceFamily Q) p B
  change biasedProb p G≤_
  rw [←biased_prob_reindex e p G]
  apply biased_prob_mono p hp hp1
  intro w hw T hT
  let f:Fin S.card→Fin n := fun i=>(e i).val
  let U := pull f T
  have hU : U∈halfspaceFamily Q :=
    halfspace_pull P f (mem_image_of_mem (pull f) hT)
  have h := hw U hU
  have im : U.image e=(univ:Finset ↥S).filter (fun j=>j.val∈T) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hj
      let i:=e.symm j
      have he:e i=j := e.apply_symm_apply j
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
      change (e i).val∈T
      rw [he]
      exact (mem_filter.mp hj).2
  rw [←im,sum_image e.injective.injOn]
  exact h

end
end Vale.CompanionSmall
