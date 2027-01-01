import ConditionalJoin
import PairAllocationTypicalJoin
import PairSmallUpperAssembly
import SmallSuccessFinal
namespace IndependentSmall
open MeasureTheory
open scoped ENNReal
theorem measurable_subset_good {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (G : Set X) (ε : ℝ≥0∞)
    (hbad : ν Gᶜ ≤ ε) :
    ∃ S : Set X, S ⊆ G ∧ MeasurableSet S ∧ 1-ε ≤ ν S := by
  let H := toMeasurable ν Gᶜ
  have hm : MeasurableSet H := measurableSet_toMeasurable ν _
  have hs : Gᶜ ⊆ H := subset_toMeasurable ν _
  refine ⟨Hᶜ,?_,hm.compl,?_⟩
  · intro x hx
    by_contra hg
    exact hx (hs hg)
  · rw [measure_compl hm (measure_ne_top ν _), measure_univ]
    have he : ν H = ν Gᶜ := measure_toMeasurable (μ:=ν) _
    rw [he]
    exact tsub_le_tsub_left hbad 1

-- The actual random upper theorem's *bad* event has small outer measure.
-- Combining that with the hull lemma certifies a measurable good subset,
-- rather than relying on measurability of the exact success predicate.
theorem random_upper_measurable_subset (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D)
    (additive:∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
           Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P}
      ≤ENNReal.ofReal (Real.exp (-c*n/40))) :
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      ∃ N:ℕ,∀ n≥N,
      ∃ S : Set (Fin n → Vale.Companion.Point d),
        MeasurableSet S ∧
        1-ENNReal.ofReal (Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n S ∧
        S ⊆ {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)} := by
  classical
  obtain ⟨k,m₀,b,hk,hm₀,hb,N,hN⟩:=Vale.CompanionSmall.random_small_upper_probability_of_additive d hd D hD additive
  refine ⟨k,m₀,b,hk,hm₀,hb,N,?_⟩
  intro n hn
  let ν:=Vale.Companion.cubePlacementMeasure d n
  let G:Set (Fin n→Vale.Companion.Point d):=
    {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
      Vale.Companion.euclideanPlacementProbability d n r t P≤
        Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)}
  have hν : ν=Measure.pi (fun _:Fin n=>Vale.CompanionSmall.pointCubeMeasure d):=Vale.CompanionSmall.cube_placement_product d n
  letI : IsProbabilityMeasure ν:=hν ▸ inferInstance
  have hB : ν Gᶜ≤ENNReal.ofReal (Real.exp (-b*n)) := by
    have he : Gᶜ={P|∃ r t,Vale.Companion.SmallRange d n r t D 1 m₀ ∧
      Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)<
        Vale.Companion.euclideanPlacementProbability d n r t P} := by
      ext P
      simp [G,not_le]
    rw [he]
    exact hN n hn
  obtain ⟨S,hS,hm,hμ⟩ := measurable_subset_good ν G _ hB
  exact ⟨S,hm,hμ,hS⟩
#print axioms measurable_subset_good
#print axioms random_upper_measurable_subset
-- Independent unconditional measurable-subset formulation of the
-- full simultaneous random conclusion, not a modification of the manuscript source.
theorem random_small_measurable_subset (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D) :
    ∃ A c C m₀ b : ℝ, 0<A ∧ 0<c ∧ 0<C ∧ 0<m₀ ∧ 0<b ∧
      ∃ N : ℕ, ∀ n≥N, ∃ S : Set (Fin n→Vale.Companion.Point d),
        MeasurableSet S ∧
        1-ENNReal.ofReal (Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n S ∧
        S ⊆ {P | ∀ r t : ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
          let p := Vale.Companion.euclideanPlacementProbability d n r t P
          let U := Vale.Companion.U d n r t
          0<p ∧ c*(r:ℝ)*U ≤ -Real.log p ∧ -Real.log p ≤ C*(r:ℝ)*U} := by
  obtain ⟨A,C,m₀,hA,hC,hm₀,H⟩ := Vale.CompanionSmall.small_success_log d hd D hD
  obtain ⟨c,m₁,b,hc,hm₁,hb,N,HN⟩ := random_upper_measurable_subset d hd D hD
    (Vale.CompanionSmall.random_small_one_sided_additive d hd D hD)
  let A' := max A 1
  let m' := max m₀ m₁
  have hA' : 0<A' := hA.trans_le (le_max_left _ _)
  have hm' : 0<m' := hm₀.trans_le (le_max_left _ _)
  refine ⟨A',c,C,m',b,hA',hc,hC,hm',hb,N,?_⟩
  intro n hn
  obtain ⟨S,hm,hμ,hS⟩ := HN n hn
  refine ⟨S,hm,hμ,?_⟩
  intro P hP r t h
  have low := Vale.CompanionSmall.small_range_weaken (le_max_left A 1) (le_max_left m₀ m₁) hm'.le h
  have up := Vale.CompanionSmall.small_range_weaken (le_max_right A 1) (le_max_right m₀ m₁) hm'.le h
  obtain ⟨_,allP⟩ := H n r t low
  obtain ⟨pos,upper⟩ := allP P
  have prob := hS hP r t up
  have log := Real.log_le_log pos prob
  rw [Real.log_exp] at log
  exact ⟨pos,by linarith,upper⟩

#print axioms random_small_measurable_subset
end IndependentSmall
