import CompanionThresholdRate
import CompanionThresholdLimits

namespace Vale.Companion
open Filter
open scoped Topology

private theorem sq_div_mono {s u t : ℝ} (ht : 0<t) (hu : 0≤u) (hs : u≤s) :
    u^2/(t+u) ≤ s^2/(t+s) := by
  rw [div_le_div_iff₀ (by linarith : 0<t+u) (by linarith : 0<t+s)]
  have H : 0≤(s-u)*(t*(s+u)+s*u) :=
    mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (mul_nonneg ht.le (add_nonneg (hu.trans hs) hu)) (mul_nonneg (hu.trans hs) hu))
  nlinarith only [H]

/-- With t/log r tending to infinity, the exact binomial rate margins
follow from the constant 1/2 bounds. This does not assume s=o(m) on
the high side: the monotonicity of s²/(t+s) handles all larger excesses. -/
theorem growing_t_rate_margins (d : ℕ) (n t : ℕ → ℕ) (valid : RateSequence n t)
    (growth : Tendsto (fun r : ℕ => (t r:ℝ)/Real.log (r:ℝ)) atTop atTop)
    (ε : ℝ) (ep : 0<ε) (e1 : ε<1) :
    ((∀ᶠ r : ℕ in atTop, (1+ε)*Real.sqrt (2*(d+1:ℝ)*(t r:ℝ)*Real.log (r:ℝ)) ≤ excess (n r) r (t r)) →
      ∀ᶠ r : ℕ in atTop, (1+ε)*(d+1:ℝ)*Real.log (r:ℝ) ≤ rate (n r) r (t r)) ∧
    ((∀ᶠ r : ℕ in atTop, excess (n r) r (t r) ≤ (1-ε)*Real.sqrt (2*(d+1:ℝ)*(t r:ℝ)*Real.log (r:ℝ))) →
      ∀ᶠ r : ℕ in atTop, rate (n r) r (t r) ≤ (1-ε)*(d+1:ℝ)*Real.log (r:ℝ)) := by
  let a : ℝ := (d+1:ℝ)
  have ap : 0<a := by dsimp [a]; positivity
  have g0 := growth.eventually_gt_atTop 0
  have tpos : ∀ᶠ r : ℕ in atTop, 0<t r := by
    filter_upwards [g0,logColour_tendsto.eventually_gt_atTop 0] with r h lp
    have h' : 0<(t r:ℝ) := by
      by_contra! z
      exact h.not_ge (div_nonpos_of_nonpos_of_nonneg z lp.le)
    exact_mod_cast h'
  constructor
  · intro high
    filter_upwards [high,valid,tpos,eventually_ge_atTop (2:ℕ),
      logColour_tendsto.eventually_gt_atTop 0,
      growth.eventually_ge_atTop (2*a*(1+ε)^2/ε^2)] with r hi val T r2 L g
    let m := mean (n r) r
    let s := excess (n r) r (t r)
    let u := (1+ε)*Real.sqrt (2*a*(t r:ℝ)*Real.log (r:ℝ))
    let l := Real.log (r:ℝ)
    let v : ℝ := t r
    have vp : 0<v := Nat.cast_pos.mpr T
    have up : 0≤u := by dsimp [u]; positivity
    have sp : u≤s := hi
    have lp : 0<l := L
    have u2 : u^2=(1+ε)^2*(2*a*v*l) := by
      dsimp [u,v,l]
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    have small : u≤ε*v := by
      have G := (le_div_iff₀ lp).mp g
      -- Direct multiply of G by ε², then by v.
      have G0 : 2*a*(1+ε)^2*l ≤ ε^2*v := by
        have H := mul_le_mul_of_nonneg_right G (sq_nonneg ε)
        rw [show (2*a*(1+ε)^2/ε^2*l)*ε^2=2*a*(1+ε)^2*l by field_simp] at H
        nlinarith only [H]
      have G1 := mul_le_mul_of_nonneg_right G0 vp.le
      have sqbd : u^2≤(ε*v)^2 := by
        rw [u2,mul_pow]
        nlinarith only [G1]
      by_contra! no
      have bad := (sq_lt_sq₀ (by positivity : 0≤ε*v) up).mpr no
      exact (not_lt_of_ge sqbd) bad
    have lower := (rate_quadratic_bounds r2 T val.2).1
    change s^2/(2*m) ≤ rate (n r) r (t r) at lower
    have mdef : m=v+s := by dsimp [m,s,v,excess]; ring
    have hM : 0<m := vp.trans_le val.2
    have mono := sq_div_mono vp up sp
    have cmp : (1+ε)*a*l ≤ u^2/(2*(v+u)) := by
      rw [le_div_iff₀ (by positivity : 0<2*(v+u)),u2]
      have H : v+u≤(1+ε)*v := by nlinarith only [small]
      have Z := mul_le_mul_of_nonneg_left H (show 0≤2*(1+ε)*a*l by positivity)
      nlinarith only [Z]
    change (1+ε)*a*l ≤ rate (n r) r (t r)
    calc
      _ ≤ u^2/(2*(v+u)) := cmp
      _ ≤ s^2/(2*(v+s)) := by
        have E (x y : ℝ) : x/(2*y)=x/y/2 := by ring
        rw [E,E]
        exact div_le_div_of_nonneg_right mono (by norm_num)
      _ = s^2/(2*m) := by rw [←mdef]
      _ ≤ _ := lower
  · intro low
    have larger : ∀ᶠ r : ℕ in atTop, (1:ℝ)/ε+1≤(r:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [low,valid,tpos,eventually_ge_atTop (2:ℕ),
      logColour_tendsto.eventually_gt_atTop 0,larger] with r lo val T r2 L big
    let m := mean (n r) r
    let s := excess (n r) r (t r)
    let u := (1-ε)*Real.sqrt (2*a*(t r:ℝ)*Real.log (r:ℝ))
    let l := Real.log (r:ℝ)
    let v : ℝ := t r
    have vp : 0<v := Nat.cast_pos.mpr T
    have mp : 0<m := vp.trans_le val.2
    have sn : 0≤s := sub_nonneg.mpr val.2
    have up : 0≤u := mul_nonneg (sub_nonneg.mpr e1.le) (Real.sqrt_nonneg _)
    have slu : s≤u := lo
    have lp : 0<l := L
    have u2 : u^2=(1-ε)^2*(2*a*v*l) := by
      dsimp [u,v,l]
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    have rp : 0<(r:ℝ) := by positivity
    have r1 : 0<(r:ℝ)-1 := by
      have r2' : (2:ℝ)≤r := by exact_mod_cast r2
      linarith
    have nm : (n r:ℝ)-m = m*((r:ℝ)-1) := by
      have eq : (n r:ℝ)=m*r := by dsimp [m,mean]; field_simp
      rw [eq]; ring
    have ratio : 1/((r:ℝ)-1)≤ε := by
      apply (div_le_iff₀ r1).mpr
      have H : 1/ε ≤ (r:ℝ)-1 := by linarith
      nlinarith only [(div_le_iff₀ ep).mp H]
    have den : v*((r:ℝ)-1)≤(n r:ℝ)-m := by
      rw [nm]; exact mul_le_mul_of_nonneg_right val.2 r1.le
    have upper := (rate_quadratic_bounds r2 T val.2).2
    change rate (n r) r (t r) ≤ s^2/(2*v)+s^2/(2*((n r:ℝ)-m)) at upper
    have sqbd := pow_le_pow_left₀ sn slu 2
    have f1 : s^2/(2*v) ≤ (1-ε)^2*a*l := by
      rw [div_le_iff₀ (by positivity : 0<2*v)]
      rw [u2] at sqbd
      nlinarith only [sqbd]
    have f2 : s^2/(2*((n r:ℝ)-m)) ≤ ε*(s^2/(2*v)) := by
      calc
        _ ≤ s^2/(2*(v*((r:ℝ)-1))) := div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
        _ = (s^2/(2*v))*(1/((r:ℝ)-1)) := by field_simp
        _ ≤ ε*(s^2/(2*v)) := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left ratio (by positivity)
    have sc : (1-ε)^2*(1+ε) ≤ 1-ε := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr e1.le) (sq_nonneg ε)]
    have endbd := mul_le_mul_of_nonneg_right sc (mul_nonneg ap.le lp.le)
    have f3 := mul_le_mul_of_nonneg_left f1 ep.le
    change rate (n r) r (t r) ≤ (1-ε)*a*l
    nlinarith only [upper,f1,f2,f3,endbd]

end Vale.Companion
