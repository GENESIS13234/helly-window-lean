import ConditionalSmallSuccess
namespace Vale.CompanionSmall
open Finset Vale.WindowLog MeasureTheory
open scoped ENNReal
noncomputable section

theorem small_range_weaken {d n r t:ℕ} {D A A' m₀ m₀':ℝ}
    (a:A≤A') (m:m₀≤m₀') (hm:0≤m₀')
    (h:Vale.Companion.SmallRange d n r t D A' m₀') :
    Vale.Companion.SmallRange d n r t D A m₀ := by
  obtain ⟨hn,hr,hm',ha,hD⟩ := h
  exact ⟨hn,hr,m.trans hm',(mul_le_mul_of_nonneg_right a
    (Real.rpow_nonneg (hm.trans hm') _)).trans ha,hD⟩


/-- Exact interface of the success-probability side. -/
def SmallSuccessSide (d:ℕ) (D:ℝ) : Prop :=
    ∃ A C' m₀:ℝ, 0<A ∧ 0<C' ∧ 0<m₀ ∧
      ∀ n r t:ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
        (0<Vale.Companion.euclideanWorst d r t n ∧
          -Real.log (Vale.Companion.euclideanWorst d r t n) ≤ C'*(r:ℝ)*Vale.Companion.U d n r t) ∧
        ∀ P:Fin n→Vale.Companion.Point d,
          0<Vale.Companion.euclideanPlacementProbability d n r t P ∧
          -Real.log (Vale.Companion.euclideanPlacementProbability d n r t P)≤C'*(r:ℝ)*Vale.Companion.U d n r t

/-- Exact interface of the success-upper-probability side. -/
def SmallUpperSide (d:ℕ) (D:ℝ) : Prop :=
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      (∀ n r t:ℕ,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanWorst d r t n≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)) ∧
      ∃ N:ℕ,∀ n≥N,
      ENNReal.ofReal (1-Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n
      {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)}

/-- Literal fixed-d,D body of the original target. -/
def SmallDeviationAt (d:ℕ) (D:ℝ) : Prop :=
    ∃ A c C m₀ c' : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ 0 < m₀ ∧ 0 < c' ∧
      (∀ n r t : ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
        let p := Vale.Companion.euclideanWorst d r t n
        let U := Vale.Companion.U d n r t
        0 < p ∧ c*(r : ℝ)*U ≤ -Real.log p ∧
          -Real.log p ≤ C*(r : ℝ)*U) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ENNReal.ofReal (1-Real.exp (-c'*(n : ℝ))) ≤
          Vale.Companion.cubePlacementMeasure d n {P | ∀ r t : ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
            let p := Vale.Companion.euclideanPlacementProbability d n r t P
            let U := Vale.Companion.U d n r t
            0 < p ∧ c*(r : ℝ)*U ≤ -Real.log p ∧
              -Real.log p ≤ C*(r : ℝ)*U}

/-- Exact max cutoffs plus monotonicity of the same simultaneous event.
Both statistical sides are actual hypotheses here, not yet claimed in this file. -/
theorem small_deviation_join (d:ℕ) (D:ℝ) (success:SmallSuccessSide d D)
    (failUpper:SmallUpperSide d D) : SmallDeviationAt d D := by
  obtain ⟨A,C,m₀,hA,hC,hm₀,H⟩ := success
  obtain ⟨c,m₁,b,hc,hm₁,hb,HU,N,HN⟩ := failUpper
  let A' := max A 1
  let m' := max m₀ m₁
  have hA' : 0<A' := hA.trans_le (le_max_left _ _)
  have hm' : 0<m' := hm₀.trans_le (le_max_left _ _)
  have low (n r t:ℕ) (h:Vale.Companion.SmallRange d n r t D A' m') :
      Vale.Companion.SmallRange d n r t D A m₀ :=
    small_range_weaken (le_max_left _ _) (le_max_left _ _) hm'.le h
  have up (n r t:ℕ) (h:Vale.Companion.SmallRange d n r t D A' m') :
      Vale.Companion.SmallRange d n r t D 1 m₁ :=
    small_range_weaken (le_max_right _ _) (le_max_right _ _) hm'.le h
  refine ⟨A',c,C,m',b,hA',hc,hC,hm',hb,?_,N,?_⟩
  · intro n r t h
    obtain ⟨⟨pos,upper⟩,_⟩ := H n r t (low n r t h)
    have prob := HU n r t (up n r t h)
    have log := Real.log_le_log pos prob
    rw [Real.log_exp] at log
    exact ⟨pos,by linarith,upper⟩
  · intro n hn
    refine (HN n hn).trans (measure_mono ?_)
    intro P hP r t h
    obtain ⟨_,allP⟩ := H n r t (low n r t h)
    obtain ⟨pos,upper⟩ := allP P
    have prob := hP r t (up n r t h)
    have log := Real.log_le_log pos prob
    rw [Real.log_exp] at log
    exact ⟨pos,by linarith,upper⟩


end
end Vale.CompanionSmall
