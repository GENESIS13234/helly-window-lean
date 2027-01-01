import PairAllocationRandomGeometry
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

abbrev AllocationGroupFiber {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2+1)) :=
  {i:Fin n//a i=j}
abbrev AllocationGroupM {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2+1)) :=
  Fintype.card (AllocationGroupFiber a j)

noncomputable def allocationGroupBad {n r d:ℕ} (a:Fin n→Fin (r/2+1))
    (j:Fin (r/2+1)) (L c:ℝ) : Set (AllocationGroupFiber a j→Vale.Companion.Point d) :=
  {P| Real.exp (-c*((AllocationGroupM a j:ℝ)/L^2)^d) <
      signedCutCapProbability
        (fun i=>WithLp.toLp 2 (P ((Fintype.equivFin (AllocationGroupFiber a j)).symm i))) L}

theorem allocationGroupBad_pair_eq {n r d:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (L c:ℝ) :
    allocationGroupBad (d:=d) a j.castSucc L c=allocatedPairBadEvent a j L c := rfl

/-- For a fixed allocation and selected genuine two-color groups,
the actual random-pair estimate plus the factorization of iid geometry
gives the probability of at least k exceptional pair geometries.
The exponent depends on the common lower bound m on their sizes,
not on the original number of labels. -/
theorem actual_allocation_many_bad (d:ℕ) (hd:2≤d) (D:ℝ) (hD:0<D) :
    ∃ c:ℝ,0<c ∧ ∃ n₀:ℕ,∀ {n r:ℕ} (a:Fin n→Fin (r/2+1))
      (G:Finset (Fin (r/2))) (L m:ℝ) (k:ℕ),
      0<L→0≤m→
      (∀ j∈G, n₀≤PairM a j ∧ 0<PairM a j ∧ m≤PairM a j ∧
         (PairM a j:ℝ)^(Vale.Companion.alpha d)≤L ∧ L≤D*Real.sqrt (PairM a j)) →
      Vale.Companion.cubePlacementMeasure d n
        {P|k≤(G.filter (fun j=>
          (fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j L c)).card}≤
        (2:ℝ≥0∞)^(r/2+1)*(ENNReal.ofReal (Real.exp (-c*m)))^k := by
  obtain ⟨c,hc,n₀,hpair⟩:=allocated_pair_bad_event_measure d hd D hD
  refine ⟨c,hc,n₀,?_⟩
  intro n r a G L m k hL hm hgood
  let G' : Finset (Fin (r/2+1)) := G.image Fin.castSucc
  let p := ENNReal.ofReal (Real.exp (-c*m))
  have hp:p≤1 := by
    change ENNReal.ofReal (Real.exp (-c*m))≤_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le hm]))
  have hB (j:Fin (r/2+1)) (hj:j∈G'):
      Measure.pi (fun _:AllocationGroupFiber a j=>pointCubeMeasure d) (allocationGroupBad a j L c)≤p := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    obtain ⟨hn,hnpos,hmlo,hlow,hhigh⟩:=hgood i hi
    rw [allocationGroupBad_pair_eq]
    refine (hpair a i L hn hnpos hL hlow hhigh).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmlo hc.le]
  have h := many_bad_allocation_blocks (pointCubeMeasure d) a G'
    (fun j=>allocationGroupBad a j L c) p hp k hB
  have hcard (P:Fin n→Vale.Companion.Point d):
      (G.filter (fun j=>(fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j L c)).card =
      (G'.filter (fun j=>allocationEquiv a P j∈allocationGroupBad a j L c)).card := by
    have he : (G.filter (fun j=>(fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j L c)).image Fin.castSucc =
        G'.filter (fun j=>allocationEquiv a P j∈allocationGroupBad a j L c) := by
      ext j
      simp only [G',mem_filter,mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi.1,rfl⟩,by simpa [allocationEquiv,allocationGroupBad_pair_eq] using hi.2⟩
      · rintro ⟨⟨i,hi,rfl⟩,hmem⟩
        exact ⟨i,⟨hi,by simpa [allocationEquiv,allocationGroupBad_pair_eq] using hmem⟩,rfl⟩
    rw [← he,Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
  rw [cube_placement_product]
  simp_rw [hcard]
  simpa [p] using h
end
end Vale.CompanionSmall
