import RandomPairFinal
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section

/-- Re-index all labels into fibers of an allocation. No coordinate
is duplicated or lost. Works for arbitrary fibers including empty ones,
and in particular for the singleton group when the color count is odd. -/
def allocationEquiv {I J X:Type*} (a:I→J) :
    (I→X) ≃ ((j:J)→{i:I//a i=j}→X) where
  toFun x j i := x i.val
  invFun y i := y (a i) ⟨i,rfl⟩
  left_inv x := rfl
  right_inv y := by
    funext j i
    obtain ⟨i,hi⟩ := i
    subst j
    rfl

/-- Actual product measure on the full list factors across allocation
fibers. This also proves independence for arbitrary measurable geometry
events in distinct groups, even for unequal group sizes. -/
theorem allocation_product_preserving {I J X:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ] (a:I→J) :
    MeasurePreserving (allocationEquiv (X:=X) a).symm
      (Measure.pi (fun j:J=> Measure.pi (fun _:{i:I//a i=j}=>μ)))
      (Measure.pi (fun _:I=>μ)) := by
  classical
  let e := allocationEquiv (X:=X) a
  have hmeas : Measurable e.symm := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (⟨i,rfl⟩:{j:I//a j=a i})).comp (measurable_pi_apply (a i))
  refine ⟨hmeas,?_⟩
  refine (Measure.pi_eq (fun s hs=>?_)).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun j:J=>Set.pi Set.univ (fun i:{i:I//a i=j}=>s i.val)) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h j i
      obtain ⟨i,hi⟩ := i
      subst j
      exact h i
    · intro h i
      exact h (a i) ⟨i,rfl⟩
  rw [hpre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  calc
    _ = ∏ v:Σ j:J,{i:I//a i=j}, μ (s v.2.val) :=
      (Fintype.prod_sigma (fun v:Σ j:J,{i:I//a i=j}=> μ (s v.2.val))).symm
    _ = _ := (Equiv.sigmaFiberEquiv a).prod_comp (fun i=>μ (s i))

/-- Exact product measure of all block events under the original
independent placement law. This equality does not assume the blocks
are already independent; it follows from the preceding reindexing. -/
theorem allocation_events_measure {I J X:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ] (a:I→J)
    (B:(j:J)→Set ({i:I//a i=j}→X)) (hB:∀ j,MeasurableSet (B j)) :
    Measure.pi (fun _:I=>μ) {x |∀ j,(allocationEquiv a x) j∈B j} =
      ∏ j, Measure.pi (fun _:{i:I//a i=j}=>μ) (B j) := by
  classical
  let e := allocationEquiv (X:=X) a
  have hm : Measurable e := by
    apply measurable_pi_lambda;intro j
    apply measurable_pi_lambda;intro i
    exact measurable_pi_apply i.val
  have hmp := allocation_product_preserving μ a
  rw [← hmp.map_eq,Measure.map_apply hmp.measurable]
  · have h : e.symm ⁻¹' {x |∀ j,e x j∈B j}=Set.pi Set.univ B := by
      ext y
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,e.apply_symm_apply,Set.mem_pi,Set.mem_univ,true_implies]
    rw [h,Measure.pi_pi]
  · have he : {x |∀ j,e x j∈B j}=e ⁻¹' Set.pi Set.univ B := by
      ext x; simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
    rw [he]
    exact (MeasurableSet.univ_pi hB).preimage hm
end
end Vale.CompanionSmall
