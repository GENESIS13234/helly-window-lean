import PairSimultaneousUnion
import PairSmallScale
namespace Vale.CompanionSmall
open Finset MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- Unconditional upper probability side of companion Theorem 3, exact
iid cube placement, simultaneous over ALL r,t in the stated small range.
This is the exponential success upper bound, not a positivity/lower
probability assertion. -/
theorem random_small_upper_probability_of_additive (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D)
    (additive:∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
           Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P}
      ≤ENNReal.ofReal (Real.exp (-c*n/40))) :
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      ∃ N:ℕ,∀ n≥N,
      Vale.Companion.cubePlacementMeasure d n
      {P|∃ r t,Vale.Companion.SmallRange d n r t D 1 m₀ ∧
        Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)<
          Vale.Companion.euclideanPlacementProbability d n r t P}≤
      ENNReal.ofReal (Real.exp (-b*n)) := by
  obtain ⟨c,m₀,hc,hm₀,hadd⟩:=additive
  let a:=c/(10*100^d)
  let b:=c/40
  let u:=2*(1/D^2)^d
  have ha:0<a:=by positivity
  have hb:0<b:=by positivity
  have hu:0<u:=by positivity
  obtain ⟨k,hk,N,hN⟩:=exponential_sum_absorption a b u ha hb hu
  obtain ⟨N',hN'⟩:=polynomial_exp_absorption b hb
  refine ⟨k,m₀,b/2,hk,hm₀,by positivity,max N N',?_⟩
  intro n hn
  let B (r t:ℕ):Set (Fin n→Vale.Companion.Point d):=
    {P|Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)<Vale.Companion.euclideanPlacementProbability d n r t P}
  have hB (r t:ℕ) (h:Vale.Companion.SmallRange d n r t D 1 m₀):
      Vale.Companion.cubePlacementMeasure d n (B r t)≤ENNReal.ofReal (Real.exp (-b*n)) := by
    have hscale:=small_actual_exponent_bounds hd hD hm₀ h
    let x:ℝ:=(r:ℝ)*Vale.Companion.U d n r t
    have hx:=hN n ((le_max_left _ _).trans hn) x hscale.1 hscale.2
    have hmeasure:=hadd n r t h
    have heb : -c*(n:ℝ)/40= -b*n := by dsimp [b];ring
    rw [heb] at hmeasure
    refine (measure_mono ?_).trans hmeasure
    intro P hP
    have he : -(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d =
        -a*x := by
      dsimp [a,x,Vale.Companion.U]
      have hratio : Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2 =
          (Vale.Companion.mean n r/(Vale.Companion.excess n r t)^2)/100 := by
        rw [mul_pow, mul_comm ((10:ℝ)^2)]
        norm_num [div_mul_eq_div_div]
      rw [hratio,div_pow]
      field_simp
      <;> ring
    change Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
      Real.exp (-b*n)<Vale.Companion.euclideanPlacementProbability d n r t P
    rw [he]
    apply hx.trans_lt
    have hp: Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)<Vale.Companion.euclideanPlacementProbability d n r t P:=hP
    simpa only [x,mul_assoc] using hp
  have hall:=smallRange_simultaneous_bad (show (0:ℝ)<1 by norm_num) hm₀ B
    (ENNReal.ofReal (Real.exp (-b*n))) hB
  refine hall.trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hN' n ((le_max_right _ _).trans hn))

/-- Exact simultaneous lower measure of the all-parameter good event,
as used in the manuscript target. -/
theorem random_small_upper_good_measure_of_additive (d:ℕ) (hd:2≤d) (D:ℝ) (hD:1≤D)
    (additive:∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
           Real.exp (-c*n/40)<Vale.Companion.euclideanPlacementProbability d n r t P}
      ≤ENNReal.ofReal (Real.exp (-c*n/40))) :
    ∃ k m₀ b:ℝ,0<k ∧ 1≤m₀ ∧ 0<b ∧
      ∃ N:ℕ,∀ n≥N,
      ENNReal.ofReal (1-Real.exp (-b*n)) ≤ Vale.Companion.cubePlacementMeasure d n
      {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)} := by
  classical
  obtain ⟨k,m₀,b,hk,hm₀,hb,N,hN⟩:=random_small_upper_probability_of_additive d hd D hD additive
  refine ⟨k,m₀,b,hk,hm₀,hb,N,?_⟩
  intro n hn
  let ν:=Vale.Companion.cubePlacementMeasure d n
  let G:Set (Fin n→Vale.Companion.Point d):=
    {P|∀ r t,Vale.Companion.SmallRange d n r t D 1 m₀ →
        Vale.Companion.euclideanPlacementProbability d n r t P≤
          Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)}
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d):=cube_placement_product d n
  letI : IsProbabilityMeasure ν:=hν ▸ inferInstance
  have hB : ν Gᶜ≤ENNReal.ofReal (Real.exp (-b*n)) := by
    have he : Gᶜ={P|∃ r t,Vale.Companion.SmallRange d n r t D 1 m₀ ∧
      Real.exp (-k*(r:ℝ)*Vale.Companion.U d n r t)<
        Vale.Companion.euclideanPlacementProbability d n r t P} := by
      ext P
      simp [G,not_le]
    rw [he]
    exact hN n hn
  have h := measure_union_le (μ:=ν) G Gᶜ
  rw [Set.union_compl_self,measure_univ] at h
  have hreal := ENNReal.toReal_mono (by simp [measure_ne_top]) h
  rw [ENNReal.toReal_one,ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hreal
  have hB' := ENNReal.toReal_mono (by simp) hB
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hB'
  have hf:1-Real.exp (-b*n)≤(ν G).toReal:=by linarith
  have hh:=ENNReal.ofReal_le_ofReal hf
  rwa [ENNReal.ofReal_toReal (measure_ne_top ν _)] at hh
end
end Vale.CompanionSmall
