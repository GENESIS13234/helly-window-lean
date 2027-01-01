import PairAllocationProduct
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Actual grouped placement law: at least k bad blocks among the selected
blocks has probability ≤2^|J| p^k when each selected block event has measure
≤p. Nonmeasurable exceptional sets are replaced by exact measurable hulls. -/
theorem many_bad_allocation_blocks {I J X:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ] (a:I→J)
    (G:Finset J) (B:(j:J)→Set ({i:I//a i=j}→X))
    (p:ℝ≥0∞) (hp:p≤1) (k:ℕ)
    (hB:∀ j∈G,Measure.pi (fun _:{i:I//a i=j}=>μ) (B j)≤p) :
    Measure.pi (fun _:I=>μ)
      {x |k≤(G.filter (fun j=>allocationEquiv a x j∈B j)).card}
      ≤ (2:ℝ≥0∞)^(Fintype.card J)*p^k := by
  classical
  let ν := Measure.pi (fun _:I=>μ)
  let μj (j:J) := Measure.pi (fun _:{i:I//a i=j}=>μ)
  let H (j:J) := toMeasurable (μj j) (B j)
  have hH (j:J) : MeasurableSet (H j) := measurableSet_toMeasurable _ _
  have hHμ (j:J) (hj:j∈G) : μj j (H j)≤p := by rw [measure_toMeasurable];exact hB j hj
  let Aset := G.powerset.filter (fun A=>A.card=k)
  let D (A:Finset J) : Set (I→X) :=
    {x |∀ j∈A, allocationEquiv a x j∈H j}
  have hsub : {x:I→X|k≤(G.filter (fun j=>allocationEquiv a x j∈B j)).card}⊆
      ⋃ A∈Aset,D A := by
    intro x hx
    let Gx := G.filter (fun j=>allocationEquiv a x j∈B j)
    change k≤Gx.card at hx
    obtain ⟨A,hA,hk⟩ := exists_subset_card_eq hx
    have hAG : A⊆G := hA.trans (filter_subset _ _)
    have hAset : A∈Aset := mem_filter.mpr ⟨mem_powerset.mpr hAG,hk⟩
    apply Set.mem_iUnion.mpr
    refine ⟨A,Set.mem_iUnion.mpr ⟨hAset,?_⟩⟩
    intro j hj
    exact subset_toMeasurable (μj j) _ ((mem_filter.mp (hA hj)).2)
  have hbound (A:Finset J) (hA:A∈Aset) : ν (D A)≤p^k := by
    let S (j:J) := if j∈A then H j else Set.univ
    have hS (j:J):MeasurableSet (S j) := by by_cases h:j∈A <;> simp [S,h,hH]
    have he : D A={x|∀ j,allocationEquiv a x j∈S j} := by
      ext x
      simp [D,S]
    rw [he,allocation_events_measure μ a S hS]
    have hk := (mem_filter.mp hA).2
    have hAG := mem_powerset.mp (mem_filter.mp hA).1
    calc
      _ ≤ ∏ j:J, if j∈A then p else 1 := by
        apply prod_le_prod
        intro j _
        by_cases hj:j∈A
        · simpa [S,hj] using hHμ j (hAG hj)
        · simp [S,hj]
      _ = p^k := by rw [prod_ite_mem];simp [hk]
  have hcard : Aset.card≤2^(Fintype.card J) := by
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powerset];exact Nat.pow_le_pow_right (by norm_num) G.card_le_univ)
  calc
    _ ≤ ν (⋃ A∈Aset,D A) := measure_mono hsub
    _ ≤ ∑ A∈Aset,ν (D A) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _A∈Aset,p^k := sum_le_sum hbound
    _ = (Aset.card:ℝ≥0∞)*p^k := by simp [nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast hcard
end
end Vale.CompanionSmall
