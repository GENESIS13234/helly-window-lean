import CompanionThresholdGrowing
import CompanionThresholdRegimes
import CompanionEuclidean
import CompanionLarge

namespace Vale.Companion
open Filter
open scoped Topology

private theorem worst_bounds (d n r t : ℕ) (hr : 0<r) :
    0≤euclideanWorst d r t n ∧ euclideanWorst d r t n≤1 := by
  obtain ⟨P,hP⟩ := (windowWorst_spec (Set.univ : Set (Point d)) Set.univ_nonempty r t n hr).1
  change _ ∧ windowWorst _ _ _ _ ≤ _
  change 1-windowWorst _ _ _ _ = _ at hP
  have b : (windowBad (Set.univ : Set (Point d)) r t n P).card≤r^n := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      (windowBad (Set.univ : Set (Point d)) r t n P).card_le_univ
  have pos : (0:ℝ)<r^n := pow_pos (Nat.cast_pos.mpr hr) _
  have p1 : ((windowBad (Set.univ : Set (Point d)) r t n P).card:ℝ)/r^n ≤1 :=
    (div_le_one pos).mpr (by exact_mod_cast b)
  have p0 : 0≤((windowBad (Set.univ : Set (Point d)) r t n P).card:ℝ)/r^n := by positivity
  unfold euclideanWorst
  constructor <;> linarith

private theorem actualRate_nonneg {n r t : ℕ} (hn : 0<n) (hr : 2≤r)
    (ht : (t:ℝ)≤mean n r) : 0≤rate n r t := by
  cases t with
  | zero =>
    rw [CompanionLarge.rate_zero_exact hn hr]
    unfold CompanionLarge.zeroRate
    have rpos : 0<(r:ℝ) := by positivity
    have r2 : (2:ℝ)≤r := by exact_mod_cast hr
    have divb : 1/(r:ℝ)≤1/2 := (div_le_iff₀ rpos).mpr (by linarith)
    have l := Real.log_nonpos (show 0≤1-1/(r:ℝ) by linarith) (show 1-1/(r:ℝ)≤1 by linarith [one_div_pos.mpr rpos])
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) l]
  | succ t =>
    have H := (rate_quadratic_bounds hr (Nat.succ_pos t) ht).1
    have mpos : 0<mean n r := (Nat.cast_pos.mpr (Nat.succ_pos t)).trans_le ht
    exact (div_nonneg (sq_nonneg _) (by positivity)).trans H

theorem rate_R_eq_exp (a n r t : ℕ) (hr : 0<r) :
    R a n r t=Real.exp (Real.log (r:ℝ)-rate n r t/(a:ℝ)) := by
  unfold R
  rw [show -rate n r t/(a:ℝ) = -(rate n r t/(a:ℝ)) by ring,Real.exp_neg,
    Real.exp_sub,Real.exp_log (Nat.cast_pos.mpr hr)]
  simp only [div_eq_mul_inv]

/-- Reuse the all-rate simplex lower bound without requiring success positivity. -/
def SimplexLowerForThreshold : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : Set V), E.Nonempty →
      ∀ h n r t : ℕ, 0 < h → Vale.RestrictedHelly E h → 0 < n → 2 ≤ r →
        (t:ℝ) ≤ Vale.Companion.mean n r → 0 ≤ Vale.Companion.rate n r t →
        (1-Real.exp (-(c/(Vale.Companion.Q n r t)^2)*Vale.Companion.R h n r t))^h ≤
          1-Vale.windowWorst E r t n

/-- The low-rate threshold is already unconditional, including bounded J.
It uses the reviewed all-range simplex failure bound, not the LD positivity. -/
theorem rateThresholdLow_of_simplex (simpLower : SimplexLowerForThreshold) (d : ℕ) (n t : ℕ → ℕ) (valid : RateSequence n t) (C : ℝ)
    (C2 : 2≤C)
    (low : ∀ᶠ r : ℕ in atTop, rate (n r) r (t r) ≤
      (d+1:ℝ)*Real.log (r:ℝ)-(d+1:ℝ)*(C+3)*Real.log (Real.log (r:ℝ))) :
    Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 0) := by
  obtain ⟨c,cp,c1,S⟩ := simpLower
  let J (r : ℕ) := rate (n r) r (t r)
  let L (r : ℕ) := Real.log (r:ℝ)
  let a : ℝ := (d+1:ℝ)
  have ap : 0<a := by dsimp [a]; positivity
  have nonneg : ∀ᶠ r : ℕ in atTop, 0≤J r := by
    filter_upwards [valid,eventually_ge_atTop (2:ℕ)] with r h hr
    exact actualRate_nonneg (by omega) hr h.2
  let g (r : ℕ) := L r-J r/a-2*Real.log (2+J r)+Real.log c
  have gt : Tendsto g atTop atTop := low_exponent_atTop ap C2 cp logColour_tendsto nonneg low
  have eg := Real.tendsto_exp_atTop.comp gt
  have neg : Tendsto (fun r => -Real.exp (g r)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eg.eventually_ge_atTop (-b)] with r h
    change -b≤Real.exp (g r) at h
    linarith
  have U : Tendsto (fun r => a*Real.exp (-Real.exp (g r))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp neg).const_mul a
  apply squeeze_zero' _ _ U
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with r hr
    exact (worst_bounds d (n r) r (t r) (by omega)).1
  · filter_upwards [valid,nonneg,eventually_ge_atTop (2:ℕ)] with r h jn hr
    have qpos : 0<2+J r := by linarith
    have eq : (c/(Q (n r) r (t r))^2)*R (d+1) (n r) r (t r) = Real.exp (g r) := by
      rw [rate_R_eq_exp _ _ _ _ (by omega)]
      unfold g Q
      rw [Nat.cast_succ]
      change c/(2+J r)^2*Real.exp (L r-J r/a)=_
      have E : Real.exp (2*Real.log (2+J r)) = (2+J r)^2 := by
        rw [← show Real.log ((2+J r)^2)=2*Real.log (2+J r) by simp only [Real.log_pow,Nat.cast_ofNat],
          Real.exp_log (pow_pos qpos _)]
      simp only [Real.exp_add,Real.exp_sub,E,Real.exp_log cp]
      ring
    have H := S (Point d) (Set.univ : Set (Point d)) Set.univ_nonempty (d+1) (n r) r (t r)
      (by omega) (euclideanHelly d) (by omega) hr h.2 jn
    rw [show -(c/(Q (n r) r (t r))^2)*R (d+1) (n r) r (t r) = -Real.exp (g r) by rw [neg_mul,eq]] at H
    have exple : Real.exp (-Real.exp (g r))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
    have bern := one_add_mul_le_pow (show -2≤ -Real.exp (-Real.exp (g r)) by linarith) (d+1)
    simp only [←sub_eq_add_neg] at bern
    unfold euclideanWorst
    change windowWorst _ _ _ _ ≤ ((d+1:ℝ))*Real.exp (-Real.exp (g r))
    push_cast at bern
    linarith only [bern,H]

/-- High-rate threshold, explicitly conditional on the exact LD target. -/
theorem rateThresholdHigh (ld : LargeDeviationTarget) (d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ, 2≤C ∧
    ∀ n t : ℕ→ℕ, RateSequence n t →
      (∀ᶠ r : ℕ in atTop, (d+1:ℝ)*Real.log (r:ℝ)+(d+1:ℝ)*(C+3)*Real.log (Real.log (r:ℝ))
        ≤ rate (n r) r (t r)) →
      Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 1) := by
  obtain ⟨D,J₀,Dp,Jp,B⟩ := ld d hd
  let C := max D 2
  have C2 : 2≤C := le_max_right _ _
  have Cp : 0<C := by linarith
  refine ⟨C,C2,?_⟩
  intro n t valid high
  let J (r : ℕ) := rate (n r) r (t r)
  let L (r : ℕ) := Real.log (r:ℝ)
  let a : ℝ := (d+1:ℝ)
  have ap : 0<a := by dsimp [a]; positivity
  let g (r : ℕ) := L r-J r/a+C*Real.log (2+J r)
  have ga := high_exponent_atBot ap Cp logColour_tendsto high
  have he : Tendsto (fun r => Real.exp (g r)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ga
  have hm : Tendsto (fun r : ℕ => Real.exp (-Real.exp (g r))) atTop (𝓝 1) := by
    have A : Tendsto Real.exp (𝓝 (-(0:ℝ))) (𝓝 (Real.exp (-(0:ℝ)))) :=
      Real.continuous_exp.continuousAt
    have H : Tendsto (fun r => Real.exp (-Real.exp (g r))) atTop (𝓝 (Real.exp (-(0:ℝ)))) := A.comp he.neg
    simpa only [neg_zero,Real.exp_zero] using H
  have larger : ∀ᶠ r : ℕ in atTop, J₀≤J r := by
    filter_upwards [high,logColour_tendsto.eventually_ge_atTop
      (max 1 (J₀/a))] with r h Lr
    have L1 : 1≤L r := (le_max_left _ _).trans Lr
    have g1 : J₀≤a*L r := by
      have b := (le_max_right (1:ℝ) (J₀/a)).trans Lr
      simpa only [mul_comm] using (div_le_iff₀ ap).mp b
    have Llog := Real.log_nonneg L1
    nlinarith only [g1,h,mul_nonneg (show 0≤a*(C+3) by positivity) Llog]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm tendsto_const_nhds
  · filter_upwards [valid,larger,eventually_ge_atTop (2:ℕ)] with r val jlarge hr
    obtain ⟨p,lo,hi⟩ := B (n r) r (t r) val.1 hr val.2 jlarge
    have q1 : 1≤2+J r := by linarith
    have qp := zero_lt_one.trans_le q1
    have big : (2+J r)^D ≤ (2+J r)^C := Real.rpow_le_rpow_of_exponent_le q1 (le_max_left _ _)
    have Rp : 0<R (d+1) (n r) r (t r) := by rw [rate_R_eq_exp _ _ _ _ (by omega)]; positivity
    have b : (2+J r)^D*min (R (d+1) (n r) r (t r)) ((R (d+1) (n r) r (t r))^(d+1)) ≤
        (2+J r)^C*R (d+1) (n r) r (t r) :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg qp.le _)).trans
        (mul_le_mul_of_nonneg_right big Rp.le)
    have eq : (2+J r)^C*R (d+1) (n r) r (t r) = Real.exp (g r) := by
      rw [rate_R_eq_exp _ _ _ _ (by omega),Real.rpow_def_of_pos qp,←Real.exp_add]
      rw [Nat.cast_succ]
      congr 1; dsimp [g,a,L,J]; ring
    change -Real.log (euclideanWorst d r (t r) (n r)) ≤
      (2+J r)^D*min (R (d+1) (n r) r (t r)) ((R (d+1) (n r) r (t r))^(d+1)) at hi
    have A := hi.trans (b.trans_eq eq)
    change Real.exp (-Real.exp (g r))≤euclideanWorst d r (t r) (n r)
    rw [←Real.exp_log p]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with r hr
    exact (worst_bounds d (n r) r (t r) (by omega)).2

/-- Full exact frozen ThresholdTarget with a single explicit outstanding LD
premise. Both growing-t sides, bounded J and zero tolerance are included. -/
theorem threshold_of_largeDeviation_and_simplex (ld : LargeDeviationTarget) (simpLower : SimplexLowerForThreshold) : ThresholdTarget := by
  intro d hd
  obtain ⟨C,C2,H⟩ := rateThresholdHigh ld d hd
  let B := (d+1:ℝ)*(C+3)
  have Bp : 0<B := by dsimp [B]; positivity
  refine ⟨B,Bp,?_,?_,?_⟩
  · intro n t valid
    exact ⟨H n t valid,rateThresholdLow_of_simplex simpLower d n t valid C C2⟩
  · exact zeroToleranceThreshold d
  · intro n t valid growth ε ep e1
    obtain ⟨hi,lo⟩ := growing_t_rate_margins d n t valid growth ε ep e1
    have margin := linear_margin logColour_tendsto (show 0<(d+1:ℝ) by positivity) Bp ep
    constructor
    · intro g
      apply H n t valid
      filter_upwards [margin,hi g] with r h h'
      dsimp [B] at h
      nlinarith only [h,h']
    · intro g
      apply rateThresholdLow_of_simplex simpLower d n t valid C C2
      filter_upwards [margin,lo g] with r h h'
      dsimp [B] at h
      nlinarith only [h,h']

#print axioms threshold_of_largeDeviation_and_simplex
#print axioms rateThresholdLow_of_simplex
#print axioms rate_quadratic_bounds

end Vale.Companion
