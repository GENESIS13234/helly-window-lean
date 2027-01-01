import RandomPairFinal
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Every parameter pair in the literal small-deviation range satisfies
r≤n and t≤n once m₀≥1 and A>0, so the simultaneous union is finite. -/
theorem smallRange_parameter_bounds {d n r t:ℕ} {D A m₀:ℝ}
    (hA:0<A) (hm₀:1≤m₀) (h:Vale.Companion.SmallRange d n r t D A m₀) :
    r≤n ∧ t≤n := by
  obtain ⟨hn,hr,hm,hs,_⟩ := h
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hmpos : (0:ℝ)<Vale.Companion.mean n r := lt_of_lt_of_le zero_lt_one (hm₀.trans hm)
  have hspos : 0<Vale.Companion.excess n r t := (mul_pos hA (Real.rpow_pos_of_pos hmpos _)).trans_le hs
  unfold Vale.Companion.mean at hmpos hm
  unfold Vale.Companion.excess Vale.Companion.mean at hspos
  constructor
  · have h' : (1:ℝ)≤(n:ℝ)/r := hm₀.trans hm
    have hh := (le_div_iff₀ hr').mp h'
    exact_mod_cast (by simpa using hh : (r:ℝ)≤n)
  · have ht : (t:ℝ)≤(n:ℝ)/r := by linarith
    have hr1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
    exact_mod_cast ht.trans (div_le_self (by positivity) hr1)

/-- Given individual bad-event measure bounds for the exact range,
the joint failure event has polynomial-times-exponential bound. No
measurability assumption on the bad-event sets is required. -/
theorem smallRange_simultaneous_bad {d n:ℕ} {D A m₀:ℝ}
    (hA:0<A) (hm₀:1≤m₀) (Bad:ℕ→ℕ→Set (Fin n→Vale.Companion.Point d))
    (p:ℝ≥0∞) (hp:∀ r t, Vale.Companion.SmallRange d n r t D A m₀ →
      Vale.Companion.cubePlacementMeasure d n (Bad r t)≤p) :
    Vale.Companion.cubePlacementMeasure d n
      {x|∃ r t,Vale.Companion.SmallRange d n r t D A m₀ ∧ x∈Bad r t}≤
      ((n+1:ℕ):ℝ≥0∞)^2*p := by
  classical
  let μ:=Vale.Companion.cubePlacementMeasure d n
  let S := ((range (n+1)).product (range (n+1))).filter (fun rt:ℕ×ℕ=>
    Vale.Companion.SmallRange d n rt.1 rt.2 D A m₀)
  have hsub : {x|∃ r t,Vale.Companion.SmallRange d n r t D A m₀ ∧ x∈Bad r t}⊆
      ⋃ rt∈S,Bad rt.1 rt.2 := by
    rintro x ⟨r,t,hr,ht⟩
    obtain ⟨hrn,htn⟩:=smallRange_parameter_bounds hA hm₀ hr
    have hmem : (r,t)∈S := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hr⟩
    exact Set.mem_iUnion.mpr ⟨(r,t),Set.mem_iUnion.mpr ⟨hmem,ht⟩⟩
  have hcard : S.card≤(n+1)^2 :=
    (card_le_card (filter_subset _ _)).trans (by simp [pow_two])
  calc
    _ ≤ μ (⋃ rt∈S,Bad rt.1 rt.2) := measure_mono hsub
    _ ≤ ∑ rt∈S,μ (Bad rt.1 rt.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _rt∈S,p := sum_le_sum (fun rt hrt=>hp _ _ (mem_filter.mp hrt).2)
    _ = (S.card:ℝ≥0∞)*p := by simp [nsmul_eq_mul]
    _ ≤ _ := by gcongr;exact_mod_cast hcard
end
end Vale.CompanionSmall
