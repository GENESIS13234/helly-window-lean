import CompanionThresholdBridgeCore

namespace Vale.Companion
open Filter
open scoped Topology

set_option maxHeartbeats 300000 in
/-- Full exact frozen RateRegimesTarget with the same explicit LD premise.
The proof handles both eventual positivity and strictness before taking logs. -/
theorem rateRegimes_of_largeDeviation (ld : LargeDeviationTarget) : RateRegimesTarget := by
  intro d hd n t valid θ hp conv
  obtain ⟨C,J₀,Cp,Jp,B⟩ := ld d hd
  let J (r : ℕ) := rate (n r) r (t r)
  let L (r : ℕ) := Real.log (r:ℝ)
  let p (r : ℕ) := euclideanWorst d r (t r) (n r)
  have Jt : Tendsto J atTop atTop := by
    apply (conv.pos_mul_atTop hp logColour_tendsto).congr'
    filter_upwards [logColour_tendsto.eventually_gt_atTop 0] with r x
    change J r/L r*L r=J r
    have lne : L r ≠ 0 := x.ne'
    field_simp [lne]
  have bound : ∀ᶠ r : ℕ in atTop,
    let R := Real.exp (L r-J r/((d+1:ℕ):ℝ))
    let Q := 2+J r
    0<p r ∧ 0<Q ∧ Q^(-C)*min R (R^(d+1))≤-Real.log (p r) ∧
      -Real.log (p r)≤Q^C*min R (R^(d+1)) := by
    filter_upwards [valid,eventually_ge_atTop (2:ℕ),Jt.eventually_ge_atTop J₀] with r val hr hj
    obtain ⟨pos,lo,hi⟩ := B (n r) r (t r) val.1 hr val.2 hj
    have eq := rate_R_eq_exp (d+1) (n r) r (t r) (by omega)
    rw [eq] at lo hi
    exact ⟨pos,by linarith,lo,hi⟩
  have G := abstract_rateRegimes (L:=L) (J:=J) (p:=p) (d+1) (by omega)
    (C:=C) (θ:=θ) Cp hp logColour_tendsto conv bound
  simpa only [L,J,p,Nat.cast_succ,Nat.cast_one] using G

#print axioms rateRegimes_of_largeDeviation
end Vale.Companion
