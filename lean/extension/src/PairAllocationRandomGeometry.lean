import PairAllocationLocalCount
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Bad geometry event for one genuine two-color fiber, defined on its
own actual labelled product placement coordinates. -/
noncomputable def allocatedPairBadEvent {n r d:ℕ} (a:Fin n→Fin (r/2+1))
    (j:Fin (r/2)) (L c:ℝ) : Set (PairFiber a j→Vale.Companion.Point d) :=
  {P| Real.exp (-c*((PairM a j:ℝ)/L^2)^d) <
    signedCutCapProbability (fun i=>WithLp.toLp 2 (P (pairFiberIndex a j i))) L}

/-- The fully unconditional random-pair estimate applies to each
individual allocation fiber with its own M, including exact product law.
Measurable hulls handle potential nonmeasurability of the cap event. -/
theorem allocated_pair_bad_event_measure (d:ℕ) (hd:2≤d) (D:ℝ) (hD:0<D) :
    ∃ c:ℝ,0<c ∧ ∃ n₀:ℕ,∀ {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) (L:ℝ),
      n₀≤PairM a j → 0<PairM a j → 0<L →
      (PairM a j:ℝ)^(Vale.Companion.alpha d)≤L → L≤D*Real.sqrt (PairM a j) →
      Measure.pi (fun _:PairFiber a j=>pointCubeMeasure d) (allocatedPairBadEvent a j L c)≤
        ENNReal.ofReal (Real.exp (-c*PairM a j)) := by
  obtain ⟨c,hc,n₀,hpair⟩ := random_pair_literal_measure d hd D hD
  refine ⟨c,hc,n₀,?_⟩
  intro n r a j L hn hnpos hL hlow hhigh
  let M := PairM a j
  let ν := Vale.Companion.cubePlacementMeasure d M
  let q : (PairFiber a j→Vale.Companion.Point d)→(Fin M→Vale.Companion.Point d) :=
    fun x i=>x (pairFiberIndex a j i)
  let B:Set (Fin M→Vale.Companion.Point d) :=
    {P|Real.exp (-c*((M:ℝ)/L^2)^d) < signedCutCapProbability (fun i=>WithLp.toLp 2 (P i)) L}
  have h := hpair M hn L hnpos hL hlow hhigh
  have hB : ν B≤ENNReal.ofReal (Real.exp (-c*M)) := h
  have hmp : MeasurePreserving q (Measure.pi (fun _:PairFiber a j=>pointCubeMeasure d)) ν :=
    pairFiber_measure_preserving a j
  let H := toMeasurable ν B
  have hsub : allocatedPairBadEvent a j L c⊆q ⁻¹' H := Set.preimage_mono (subset_toMeasurable ν B)
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hmp.measurable (measurableSet_toMeasurable _ _),hmp.map_eq,measure_toMeasurable]
  exact hB
end
end Vale.CompanionSmall
