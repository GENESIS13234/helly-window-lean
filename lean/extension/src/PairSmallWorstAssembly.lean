import PairSmallUpperAssembly
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section

/-- The same constant exponential upper bound for the exact infimum over
placements follows from existence of a good positive-measure placement;
the simultaneous probability bound remains literal. -/
theorem small_upper_worst_and_random_of_additive (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D)
    (additive:∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
           Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P}
      ≤ENNReal.ofReal (Real.exp (-c*n/40))) :
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      (∀ n r t:ℕ,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanWorst d r t n≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)) ∧
      ∃ N:ℕ,∀ n≥N,
      ENNReal.ofReal (1-Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n
      {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)} := by
  classical
  obtain ⟨k,m₀,b,hk,hm₀,hb,N,hN⟩:=random_small_upper_good_measure_of_additive d hd D hD additive
  let m₁:=max m₀ (N:ℝ)
  have hmin:∀ (n r t:ℕ), Vale.Companion.SmallRange d n r t D 1 m₁ →
      Vale.Companion.SmallRange d n r t D 1 m₀ := fun n r t h=>
    ⟨h.1,h.2.1,(le_max_left _ _).trans h.2.2.1,h.2.2.2⟩
  refine ⟨k,m₁,b,hk,hm₀.trans (le_max_left _ _),hb,?_,N,?_⟩
  · intro n r t hsmall
    have hn0:0<n:=hsmall.1
    have hr:0<r:=by have := hsmall.2.1;omega
    have hr1: (1:ℝ)≤r:=by exact_mod_cast (show 1≤r by omega)
    have hn: N≤n := by
      have hh: (N:ℝ)≤Vale.Companion.mean n r:=(le_max_right _ _).trans hsmall.2.2.1
      unfold Vale.Companion.mean at hh
      exact_mod_cast hh.trans (div_le_self (by positivity) hr1)
    let G:Set (Fin n→Vale.Companion.Point d):=
      {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)}
    have hpos:0<(Vale.Companion.cubePlacementMeasure d n) G := by
      refine lt_of_lt_of_le ?_ (hN n hn)
      rw [ENNReal.ofReal_pos]
      have h:Real.exp (-b*n)<1:=Real.exp_lt_one_iff.mpr (by
        have hn':(0:ℝ)<n:=by exact_mod_cast hn0
        nlinarith only [mul_pos hb hn'])
      linarith
    have hne:G.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hpos
      exact (lt_irrefl _) hpos
    obtain ⟨P,hP⟩:=hne
    have hp:=hP r t (hmin n r t hsmall)
    let Q:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)):=fun i=>⟨P i,Set.mem_univ _⟩
    have hworst:=windowWorst_spec (Set.univ:Set (Vale.Companion.Point d)) Set.univ_nonempty r t n hr
    have hle:=hworst.2 (show ((windowBad Set.univ r t n Q).card:ℝ)/(r:ℝ)^n∈
      {q:ℝ|∃ P:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)),q=((windowBad Set.univ r t n P).card:ℝ)/(r:ℝ)^n}
      from ⟨Q,rfl⟩)
    unfold Vale.Companion.euclideanWorst
    unfold Vale.Companion.euclideanPlacementProbability Vale.Companion.placementProbability at hp
    change (1-(windowBad Set.univ r t n Q).card/(r:ℝ)^n)≤_ at hp
    linarith
  · intro n hn
    refine (hN n hn).trans (measure_mono ?_)
    intro P hP r t h
    exact hP r t (hmin n r t h)
end
end Vale.CompanionSmall
