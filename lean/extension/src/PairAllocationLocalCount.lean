import PairAllocationLocal
import PairAllocationBadCount
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

abbrev PairWord {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :=
  PairFiber a j→{c:Fin r//pairGroup c=j.castSucc}

/-- Exact binary local-word reindexing, including empty label fibers. -/
noncomputable def allocatedPairWordEquiv {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :
    PairWord a j ≃ (Fin (PairM a j)→Bool) :=
  Equiv.arrowCongr (pairFiberIndex a j).symm (pairGroupFiberEquiv j)

theorem allocatedPairWordEquiv_apply {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (u:PairWord a j) : allocatedPairWordEquiv a j u=allocatedPairSigns a j u := by
  rfl

noncomputable def localPairCapWords {n r d:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (P:Fin n→ED d) (L:ℝ) : Finset (PairWord a j) :=
  univ.filter (fun u=>
    let signs := allocatedPairSigns a j u
    let x := allocatedPairPlacement a j P
    ∀ θ:ED d,‖θ‖≤1→∀ s:ℝ,
      |2*projectedCumulative (fun i=>if signs i then (1:ℝ) else -1)
        (fun i=>⟪θ,x i⟫_ℝ) s-(∑ i,if signs i then (1:ℝ) else -1)|≤L)

/-- Exactly the probability of the local accepted sign words in the
uniform binary word space, with labels fixed by the allocation. -/
theorem localPairCapWords_probability {n r d:ℕ}
    (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) (P:Fin n→ED d) (L:ℝ) :
    ((localPairCapWords a j P L).card:ℝ)/(2:ℝ)^(PairM a j) =
      signedCutCapProbability (allocatedPairPlacement a j P) L := by
  classical
  let e := allocatedPairWordEquiv a j
  let S := univ.filter (fun w:Fin (PairM a j)→Bool =>
      ∀ θ:ED d,‖θ‖≤1→∀ s:ℝ,
        |2*projectedCumulative (fun i=>if w i then (1:ℝ) else -1)
          (fun i=>⟪θ,allocatedPairPlacement a j P i⟫_ℝ) s-
            (∑ i,if w i then (1:ℝ) else -1)|≤L)
  have hmap : (localPairCapWords a j P L).map e.toEmbedding=S := by
    ext w
    simp only [mem_map,mem_filter,mem_univ,true_and,e,Equiv.toEmbedding_apply,localPairCapWords,S]
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa only [allocatedPairWordEquiv_apply] using hu
    · intro hw
      refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
      have he : allocatedPairSigns a j (e.symm w)=w := by
        rw [← allocatedPairWordEquiv_apply]
        exact e.apply_symm_apply w
      simpa only [he] using hw
  have hcard : (localPairCapWords a j P L).card=S.card := by rw [← hmap,card_map]
  unfold signedCutCapProbability
  rw [hcard]

/-- Actual successful allocated words have their local components in the
literal cap sets for each pair satisfying M−2t−2≤L. -/
theorem successful_allocated_word_mem_cap {n r d t:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (a:Fin n→Fin (r/2+1))
    (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i})
    (success:¬WindowFail Set.univ t P w.val)
    (j:Fin (r/2)) (L:ℝ) (hL:(PairM a j:ℝ)-2*t-2≤L) :
    allocatedWordEquiv a pairGroup w j.castSucc∈
      localPairCapWords a j (fun i=>(P i).val) L := by
  apply mem_filter.mpr
  exact ⟨mem_univ _,allocated_pair_success_cap P a w success j L hL⟩

/-- The actual group product measure is reindexed into the canonical
iid cube placement measure of its M labels. -/
theorem pairFiber_measure_preserving {n r d:ℕ}
    (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :
    MeasurePreserving (fun x:PairFiber a j→Vale.Companion.Point d=>fun i:Fin (PairM a j)=>x (pairFiberIndex a j i))
      (Measure.pi (fun _:PairFiber a j=>pointCubeMeasure d))
      (Vale.Companion.cubePlacementMeasure d (PairM a j)) := by
  rw [cube_placement_product]
  have h := measurePreserving_piCongrLeft
    (fun _:Fin (PairM a j)=>pointCubeMeasure d) (pairFiberIndex a j).symm
  convert h using 1
  funext x i
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  simp

end
end Vale.CompanionSmall
