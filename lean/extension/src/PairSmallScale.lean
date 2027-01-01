import PairAllocationRange
namespace Vale.CompanionSmall
open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem small_real_ratio_power (d:ℕ) (hd:0<d) (m L:ℝ) (hm:0<m) (hL:0<L)
    (hsmall:m^(Vale.Companion.alpha d)≤L) :
    (m/L^2)^d≤m := by
  let a:=Vale.Companion.alpha d
  have hd':(0:ℝ)<d := by exact_mod_cast hd
  have ha : a*2+1/(d:ℝ)=1 := by dsimp [a,Vale.Companion.alpha];field_simp;ring
  change m^a≤L at hsmall
  have hL2 : m^(a*2)≤L^2 := by
    rw [Real.rpow_mul hm.le,Real.rpow_ofNat]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) hsmall _
  have hratio : m/L^2≤m^(1/(d:ℝ)) := by
    apply (div_le_iff₀ (by positivity : 0<L^2)).mpr
    calc
      _ = m^(a*2+1/(d:ℝ)) := by rw [ha,Real.rpow_one]
      _ = m^(a*2)*m^(1/(d:ℝ)) := Real.rpow_add hm _ _
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hm.le _)
  have h := pow_le_pow_left₀ (by positivity : 0≤m/L^2) hratio d
  rw [← Real.rpow_mul_natCast hm.le,one_div,mul_comm,mul_inv_cancel₀ hd'.ne',Real.rpow_one] at h
  exact h

theorem small_actual_exponent_bounds {d n r t:ℕ} {D m₀:ℝ}
    (hd:2≤d) (hD:1≤D) (hm₀:1≤m₀)
    (hsmall:Vale.Companion.SmallRange d n r t D 1 m₀) :
    2*(1/D^2)^d≤(r:ℝ)*Vale.Companion.U d n r t ∧
      (r:ℝ)*Vale.Companion.U d n r t≤n := by
  let m:=Vale.Companion.mean n r
  let s:=Vale.Companion.excess n r t
  obtain ⟨hn,hr,hm,hlo,hhi⟩:=hsmall
  have hmpos:0<m := zero_lt_one.trans_le (hm₀.trans hm)
  have hs:0<s := (Real.rpow_pos_of_pos hmpos _).trans_le (by simpa using hlo)
  have hmr : m*(r:ℝ)=n := by
    dsimp [m,Vale.Companion.mean]
    have hr0:(r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
    field_simp
  have hsq : s^2≤D^2*m := by
    have h := pow_le_pow_left₀ hs.le hhi 2
    rw [mul_pow,Real.sq_sqrt hmpos.le] at h
    exact h
  have hratio:1/D^2≤m/s^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_comm] using hsq
  have hpow := pow_le_pow_left₀ (by positivity : 0≤1/D^2) hratio d
  have hr2:(2:ℝ)≤r:=by exact_mod_cast hr
  have hupper:=small_real_ratio_power d (by omega) m s hmpos hs (by simpa using hlo)
  change _≤(r:ℝ)*(m/s^2)^d ∧ _≤_
  constructor
  · calc
      _ ≤ (r:ℝ)*(1/D^2)^d := mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · rw [←hmr,mul_comm m]
    exact mul_le_mul_of_nonneg_left hupper (by positivity)

theorem exponential_sum_absorption (a b u:ℝ) (ha:0<a) (hb:0<b) (hu:0<u) :
    ∃ k:ℝ,0<k ∧ ∃ N:ℕ,∀ n≥N,∀ x:ℝ,u≤x→x≤n→
      Real.exp (-a*x)+Real.exp (-b*n)≤Real.exp (-k*x) := by
  let k:=min (a/2) (b/2)
  have hk:0<k:=lt_min (by positivity) (by positivity)
  have hka:k≤a/2:=min_le_left _ _
  have hkb:k≤b/2:=min_le_right _ _
  let e:=1-Real.exp (-k*u)
  have he:0<e := by dsimp [e];have h:=Real.exp_lt_one_iff.mpr (show -k*u<0 by nlinarith only [mul_pos hk hu]);linarith
  have ht : Tendsto (fun n:ℕ=>Real.exp (-(b/2)*(n:ℝ))) atTop (𝓝 0) := by
    have hf : Tendsto (fun n:ℕ=>(b/2)*(n:ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (show 0<b/2 by positivity)
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hf using 1
    ext n
    simp [Function.comp_apply,neg_mul]
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨k,hk,N,?_⟩
  intro n hn x hux hxn
  have hx:0<x:=hu.trans_le hux
  have h1:Real.exp (-a*x)≤Real.exp (-k*x)*Real.exp (-k*u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hka hx.le,mul_le_mul_of_nonneg_left hux hk.le]
  have h2:Real.exp (-b*n)≤Real.exp (-k*x)*e := by
    calc
      _ = Real.exp (-k*x)*Real.exp (-b*n+k*x) := by rw [←Real.exp_add];congr 1;ring
      _ ≤ Real.exp (-k*x)*Real.exp (-(b/2)*n) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hxn hk.le,mul_le_mul_of_nonneg_right hkb (Nat.cast_nonneg n)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN n hn).le (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (-k*x)*Real.exp (-k*u)+Real.exp (-k*x)*e := add_le_add h1 h2
    _ = _ := by dsimp [e];ring

theorem polynomial_exp_absorption (b:ℝ) (hb:0<b) :
    ∃ N:ℕ,∀ n≥N,
      ((n+1:ℕ):ℝ)^2*Real.exp (-b*n)≤Real.exp (-(b/2)*n) := by
  let v:=b/2
  have hv:0<v:=by positivity
  have ht : Tendsto (fun n:ℕ=>(v*(n:ℝ))^2*Real.exp (-(v*(n:ℝ)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds (show 0<v^2/4 by positivity)))
  refine ⟨max N 1,?_⟩
  intro n hn
  have h0:1≤n:=(le_max_right _ _).trans hn
  have h0':(1:ℝ)≤n:=by exact_mod_cast h0
  have h := hN n ((le_max_left _ _).trans hn)
  have hpow:(((n+1:ℕ):ℝ)^2)≤4*(n:ℝ)^2 := by
    push_cast
    nlinarith only [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤(n:ℝ)*3+1 by positivity)]
  have hh:((n+1:ℕ):ℝ)^2*Real.exp (-v*n)≤1 := by
    have h' := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-v*n)).le
    have hvv:0<v^2:=sq_pos_of_pos hv
    have h'' : v^2*((n+1:ℕ):ℝ)^2*Real.exp (-v*n)≤v^2 := by
      calc
        _ = v^2*(((n+1:ℕ):ℝ)^2*Real.exp (-v*n)) := by ring
        _ ≤ v^2*(4*(n:ℝ)^2*Real.exp (-v*n)) := mul_le_mul_of_nonneg_left h' hvv.le
        _ = 4*((v*(n:ℝ))^2*Real.exp (-(v*(n:ℝ)))) := by ring_nf
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left (by simpa [mul_assoc] using h'') hvv
  calc
    _ = (((n+1:ℕ):ℝ)^2*Real.exp (-v*n))*Real.exp (-v*n) := by
      rw [mul_assoc,←Real.exp_add];congr 2;dsimp [v];ring
    _ ≤ 1*Real.exp (-v*n) := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by simp [v]
end
end Vale.CompanionSmall
