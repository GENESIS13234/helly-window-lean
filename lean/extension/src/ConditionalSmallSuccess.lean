import SmallScaleTree

namespace Vale.CompanionSmall
open Finset Vale.WindowLog
open scoped Classical
noncomputable section

/-- The success-lower-probability half of the companion small-range result,
on the exact original worst and every fixed placement. The sole remaining
statistical premise is the local biased halfspace-event mass. -/
theorem small_success_log_of_biased (d:ℕ) (hd:2≤d)
    {Q C B:ℝ} (hQ:0<Q) (hC:0<C) (hB:0<B)
    (oracle:UniformBiasedTraceMass d Q C B)
    (D:ℝ) (hD:1≤D) :
    ∃ A C' m₀ : ℝ, 0<A ∧ 0<C' ∧ 0<m₀ ∧
      ∀ n r t:ℕ, Vale.Companion.SmallRange d n r t D A m₀ →
        (0<Vale.Companion.euclideanWorst d r t n ∧
          -Real.log (Vale.Companion.euclideanWorst d r t n) ≤ C'*(r:ℝ)*Vale.Companion.U d n r t) ∧
        ∀ P:Fin n→Vale.Companion.Point d,
          0<Vale.Companion.euclideanPlacementProbability d n r t P ∧
          -Real.log (Vale.Companion.euclideanPlacementProbability d n r t P)≤C'*(r:ℝ)*Vale.Companion.U d n r t := by
  classical
  obtain ⟨A,J,hA,hJ,scale⟩ := small_tree_scale d hd hQ hB hD
  refine ⟨A,2*C*J,1,hA,by positivity,by norm_num,?_⟩
  intro n r t hrange
  obtain ⟨hn,hr,hm,lo,hi⟩ := hrange
  let m := Vale.Companion.mean n r
  let s := Vale.Companion.excess n r t
  have mp:0<m := by change 1≤m at hm; linarith
  have sp:0<s := lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos mp _)) lo
  have sm:s≤m := sub_le_self _ (Nat.cast_nonneg t)
  obtain ⟨z,hz,ls,pop,margin,bd⟩ := scale m s hm sp sm lo hi
  have strict : (t:ℝ)<(n:ℝ)/r-((d:ℝ)+1)*20*smallNoise d B ((n:ℝ)/r) z := by
    change (t:ℝ)<m-((d:ℝ)+1)*20*smallNoise d B m z
    dsimp [s,Vale.Companion.excess] at margin sp
    linarith only [margin,sp]
  have allP (P:Fin n→↥(Set.univ:Set (Vale.Companion.Point d))) :
      let p := uniformAvg (fun w:Fin n→Fin r=>if ¬WindowFail Set.univ t P w then (1:ℝ) else 0)
      0<p ∧ -Real.log p≤ (2*C*J)*(r:ℝ)*Vale.Companion.U d n r t := by
    have h := tree_pointwise_success oracle hC.le hB.le hz (by omega:0<r) P mp ls pop strict
    refine ⟨h.1,h.2.trans ?_⟩
    have mul := mul_le_mul_of_nonneg_right bd (show 0≤2*C*(r:ℝ) by positivity)
    change 2*C*z*(r:ℝ)≤2*C*J*(r:ℝ)*(m/s^2)^d
    nlinarith only [mul]
  refine ⟨?_,?_⟩
  · exact worst_transfer Set.univ t Set.univ_nonempty (by omega) _ allP
  · intro P
    have h:=allP (fun j=>⟨P j,Set.mem_univ _⟩)
    dsimp only at h
    rw [actual_success Set.univ t _ (by omega)] at h
    exact h

end
end Vale.CompanionSmall
