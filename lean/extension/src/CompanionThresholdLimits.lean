import CompanionTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Vale.Companion
open Filter
open scoped Topology

theorem logColour_tendsto : Tendsto (fun r : ℕ => Real.log (r:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_ratio_zero {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) :
    Tendsto (fun r => Real.log (L r)/L r) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl

theorem log_shift_ratio_zero {L J : ℕ → ℝ} {θ : ℝ} (hl : Tendsto L atTop atTop)
    (hθ : 0 < θ) (hj : Tendsto (fun r => J r/L r) atTop (𝓝 θ)) :
    Tendsto (fun r => Real.log (2+J r)/L r) atTop (𝓝 0) := by
  have t2 : Tendsto (fun r => (2:ℝ)/L r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have ratio : Tendsto (fun r => (2+J r)/L r) atTop (𝓝 θ) := by
    simpa only [add_div,zero_add] using t2.add hj
  have part := (ratio.log hθ.ne').div_atTop hl
  have limit := (log_ratio_zero hl).add part
  simp only [zero_add] at limit
  apply limit.congr'
  filter_upwards [hl.eventually_gt_atTop 0,ratio.eventually_const_lt hθ] with r hL hQ
  have qpos : 0 < 2+J r := (div_pos_iff.mp hQ).resolve_right (fun h => hL.not_gt h.2)
    |>.1
  rw [← add_div,←Real.log_mul hL.ne' (div_pos qpos hL).ne']
  rw [mul_div_cancel₀ _ hL.ne']

/-- Uniform exponential decay on the entire high-rate side of the threshold.
The second case is required for rates arbitrarily larger than log r. -/
theorem high_exponent_atBot {L J : ℕ → ℝ} {a C : ℝ} (ha : 0<a) (hC : 0<C)
    (hl : Tendsto L atTop atTop)
    (high : ∀ᶠ r in atTop, a*L r + a*(C+3)*Real.log (L r) ≤ J r) :
    Tendsto (fun r => L r-J r/a+C*Real.log (2+J r)) atTop atBot := by
  have ll := Real.tendsto_log_atTop.comp hl
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_lt_const
      (show (0:ℝ)<1/(8*a*C) by positivity))
  apply tendsto_atBot.2
  intro b
  filter_upwards [high,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop  (max (2/a) (M/a)),
    hl.eventually_ge_atTop (Real.log 2 * (8*C)),
    hl.eventually_ge_atTop  (-2*b),
    ll.eventually_ge_atTop (max 0 ((C*Real.log (2*a+2)-b)/3))] with r hh h1 hM' h2 hb hll
  have lp : 0 < L r := zero_lt_one.trans_le h1
  have ln : 0 ≤ Real.log (L r) := Real.log_nonneg h1
  have J0 : a*L r ≤ J r := by nlinarith [mul_nonneg (show 0 ≤ a*(C+3) by positivity) ln]
  have jp := (mul_pos ha lp).trans_le J0
  have qp : 0 < 2+J r := by linarith
  by_cases near : J r ≤ 2*a*L r
  · have logbd : Real.log (2+J r) ≤ Real.log (L r)+Real.log (2*a+2) := by
      rw [←Real.log_mul lp.ne' (by positivity : 2*a+2 ≠ 0)]
      exact Real.log_le_log qp (by nlinarith)
    have bound := mul_le_mul_of_nonneg_left logbd hC.le
    have H : (C+3)*Real.log (L r) ≤ J r/a-L r := by
      rw [le_sub_iff_add_le,le_div_iff₀ ha]
      nlinarith only [hh]
    have lb : (C*Real.log (2*a+2)-b)/3 ≤ Real.log (L r) := (le_max_right _ _).trans hll
    linarith only [bound,H,lb]
  · have jM : M ≤ J r := by
      have H := (le_max_right _ _).trans hM'
      exact ((div_le_iff₀ ha).mp H).trans (by simpa only [mul_comm] using J0)
    have j2 : 2 ≤ J r := by
      have ml := (le_max_left (2/a) (M/a)).trans hM'
      exact ((div_le_iff₀ ha).mp ml).trans (by simpa only [mul_comm] using J0)
    have hrat := hM _ jM
    have H := (div_lt_iff₀ jp).mp hrat
    have logbd : Real.log (2+J r) ≤ Real.log (J r)+Real.log 2 := by
      rw [← Real.log_mul jp.ne' (by norm_num : (2:ℝ)≠0)]
      exact Real.log_le_log qp (by linarith)
    have B : C*Real.log (J r) ≤ J r/(8*a) := by
      have Z := mul_le_mul_of_nonneg_left H.le hC.le
      convert Z using 1 <;> field_simp <;> ring
    have D : C*Real.log 2 ≤ J r/(8*a) := by
      apply (le_div_iff₀ (by positivity : 0 < 8*a)).mpr
      calc
        _ = a*(Real.log 2*(8*C)) := by ring
        _ ≤ a*L r := mul_le_mul_of_nonneg_left h2 ha.le
        _ ≤ J r := J0
    have HJ : 2*L r ≤ J r/a := by
      rw [le_div_iff₀ ha]
      nlinarith only [le_of_not_ge near]
    have K := mul_le_mul_of_nonneg_left logbd hC.le
    rw [show J r/(8*a)= (J r/a)/8 by ring] at B D
    linarith only [B,D,HJ,K,hb]

/-- Lower-side cost diverges even if J remains bounded. -/
theorem low_exponent_atTop {L J : ℕ → ℝ} {a C c : ℝ} (ha : 0<a)
    (hC : 2≤C) (hc : 0<c) (hl : Tendsto L atTop atTop)
    (nonneg : ∀ᶠ r in atTop, 0≤J r)
    (low : ∀ᶠ r in atTop, J r ≤ a*L r-a*(C+3)*Real.log (L r)) :
    Tendsto (fun r => L r-J r/a-2*Real.log (2+J r)+Real.log c) atTop atTop := by
  have ll := Real.tendsto_log_atTop.comp hl
  apply tendsto_atTop.2
  intro b
  filter_upwards [nonneg,low,hl.eventually_ge_atTop 1,
    ll.eventually_ge_atTop (max 0 ((b+2*Real.log (a+2)-Real.log c)/3))] with r jn hL l1 llog
  have lp : 0<L r := zero_lt_one.trans_le l1
  have ln := Real.log_nonneg l1
  have Jup : J r ≤ a*L r := by nlinarith [mul_nonneg (show 0≤a*(C+3) by positivity) ln]
  have logbd : Real.log (2+J r) ≤ Real.log (L r)+Real.log (a+2) := by
    rw [←Real.log_mul lp.ne' (by positivity : a+2≠0)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have HL : (C+3)*Real.log (L r) ≤ L r-J r/a := by
    have A : J r/a ≤ L r-(C+3)*Real.log (L r) := by
      apply (div_le_iff₀ ha).mpr
      nlinarith only [hL]
    linarith
  have hlog : (b+2*Real.log (a+2)-Real.log c)/3 ≤ Real.log (L r) := (le_max_right _ _).trans llog
  nlinarith only [HL,logbd,hlog,mul_nonneg (show 0≤C-2 by linarith) ln]

/-- For linear separation in units of log r, the log-log margin follows. -/
theorem linear_margin {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) {a B ε : ℝ}
    (ha : 0<a) (hb : 0<B) (he : 0<ε) :
    ∀ᶠ r in atTop, B*Real.log (L r) ≤ ε*a*L r := by
  filter_upwards [(log_ratio_zero hl).eventually_lt_const
      (show 0<ε*a/B by positivity),hl.eventually_gt_atTop 0] with r H hp
  have K := (div_lt_iff₀ hp).mp H
  rw [div_mul_eq_mul_div,lt_div_iff₀ hb] at K
  nlinarith

end Vale.Companion
