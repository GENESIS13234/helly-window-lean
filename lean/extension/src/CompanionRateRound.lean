import CompanionTiltCost

/-! Rate comparison under equal-site division and integer rounding.
The proof uses the two-term log-sum inequality and elementary logs,
not derivatives or asymptotic approximations. -/
namespace Vale.CompanionLarge

noncomputable def realRate (N x p : ℝ) : ℝ :=
    N*bernoulliKL (x/N) p

theorem realRate_eq {N x p : ℝ} (hN : 0 < N) (hp : 0 < p) (hp1 : p < 1) :
    realRate N x p =
      x*Real.log (x/(N*p)) + (N-x)*Real.log ((N-x)/(N*(1-p))) := by
  have e1 : N*(x/N) = x := by field_simp
  have e2 : N*(1-x/N) = N-x := by field_simp
  have e3 : (x/N)/p = x/(N*p) := by ring
  have e4 : (1-x/N)/(1-p) = (N-x)/(N*(1-p)) := by field_simp
  rw [realRate,bernoulliKL,mul_add,←mul_assoc,e1,e3,←mul_assoc,e2,e4]

theorem rate_scale {N x p a : ℝ} (ha : 0 < a) (hn : 0 < N) :
    realRate (N/a) (x/a) p = realRate N x p / a := by
  have qeq : (x/a)/(N/a) = x/N := by field_simp
  rw [realRate,realRate,qeq]
  ring

/-- The direct log-sum inequality with positive summands. -/
theorem log_sum_two {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    (u+v)*Real.log ((u+v)/(a+b)) ≤ u*Real.log (u/a)+v*Real.log (v/b) := by
  let z := (u+v)/(a+b)
  have zp : 0 < z := div_pos (by positivity) (by positivity)
  have H1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos zp ha) hu)) hu.le
  have H2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos zp hb) hv)) hv.le
  rw [Real.log_div (mul_pos zp ha).ne' hu.ne', Real.log_mul zp.ne' ha.ne'] at H1
  rw [Real.log_div (mul_pos zp hb).ne' hv.ne', Real.log_mul zp.ne' hb.ne'] at H2
  have E : u*(z*a/u-1)+v*(z*b/v-1)=0 := by
    dsimp [z]
    field_simp
    <;> ring
  have K := add_le_add H1 H2
  rw [E] at K
  rw [Real.log_div hu.ne' ha.ne',Real.log_div hv.ne' hb.ne']
  change (u+v)*Real.log z ≤ _
  linarith only [K]

/-- Adding real-valued trial mass with zero successes costs at most its
zero-success divergence; this includes x=0. -/
theorem rate_extend {V N x p : ℝ} (hV : 0 < V) (hVN : V < N)
    (hx : 0 ≤ x) (xV : x < V) (hp : 0 < p) (hp1 : p < 1) :
    realRate N x p ≤ realRate V x p + (N-V)*Real.log (1/(1-p)) := by
  have hN := hV.trans hVN
  have δp : 0 < N-V := sub_pos.2 hVN
  have C : 0 < V*(1-p) := mul_pos hV (sub_pos.2 hp1)
  have A : 0 < V-x := sub_pos.2 xV
  have B : 0 < (N-V)*(1-p) := mul_pos δp (sub_pos.2 hp1)
  have first : x*Real.log (x/(N*p)) ≤ x*Real.log (x/(V*p)) := by
    rcases hx.eq_or_lt with eq | xp
    · simp [←eq]
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos xp (mul_pos hN hp)) ?_) hx
      exact div_le_div_of_nonneg_left hx (mul_pos hV hp) (mul_le_mul_of_nonneg_right hVN.le hp.le)
  have second := log_sum_two A δp C B
  have e1 : V-x+(N-V)=N-x := by ring
  have e2 : V*(1-p)+(N-V)*(1-p) = N*(1-p) := by ring
  have e3 : (N-V)/((N-V)*(1-p)) = 1/(1-p) := by field_simp
  rw [e1,e2,e3] at second
  rw [realRate_eq hN hp hp1,realRate_eq hV hp hp1]
  linarith only [first,second]

theorem realRate_ge_sqrt {N x p : ℝ} (hN : 0 < N) (hx : 0 < x) (hxp : x ≤ N*p)
    (hp : 0 < p) (hp1 : p < 1) :
    N*p*(1-Real.sqrt (x/(N*p)))^2 ≤ realRate N x p := by
  have q : x/N ≤ p := (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hxp)
  have K := mul_le_mul_of_nonneg_left (kl_ge_sqrt (div_pos hx hN) q hp1) hN.le
  unfold realRate
  simpa [mul_assoc,div_div] using K

/-- For k≈x with 0≤x−k≤1, the exact rounded rate cost is bounded
by a universal additive term plus (x−k) log(μ/x). -/
theorem rate_round_loss {N x k p : ℝ} (hN : 0 < N) (hx : 0 < x)
    (hk : 0 ≤ k) (hkx : k ≤ x) (round : x-k ≤ 1)
    (mean : x ≤ N*p) (hp : 0 < p) (hp2 : p ≤ 1/2) :
    realRate N k p ≤ realRate N x p + (x-k)*Real.log ((N*p)/x) + 3 := by
  let μ := N*p
  let δ := x-k
  have μp : 0 < μ := mul_pos hN hp
  have δnon : 0 ≤ δ := sub_nonneg.2 hkx
  have hp1 : p < 1 := by linarith
  have xN : x ≤ N/2 := by
    have H := mul_le_mul_of_nonneg_left hp2 hN.le
    nlinarith only [H,mean]
  have Nx : 0 < N-x := by linarith
  have Nk : 0 < N-k := by linarith
  have Np : 0 < N*(1-p) := mul_pos hN (sub_pos.2 hp1)
  have a : k*Real.log (k/μ) - x*Real.log (x/μ) ≤ δ*Real.log (μ/x) := by
    rcases hk.eq_or_lt with hk0 | kp
    · simp [←hk0,δ,Real.log_div hx.ne' μp.ne',Real.log_div μp.ne' hx.ne']
      ring_nf
      exact le_rfl
    · have logle : Real.log k ≤ Real.log x := Real.log_le_log kp hkx
      rw [Real.log_div kp.ne' μp.ne',Real.log_div hx.ne' μp.ne',
        Real.log_div μp.ne' hx.ne']
      dsimp [δ]
      nlinarith only [mul_le_mul_of_nonneg_left logle kp.le]
  have b1 : Real.log ((N-x)/(N*(1-p))) ≤ 1 := by
    calc
      _ ≤ (N-x)/(N*(1-p))-1 := Real.log_le_sub_one_of_pos (div_pos Nx Np)
      _ ≤ _ := by
        rw [sub_le_iff_le_add,show (1:ℝ)+1=2 by norm_num]
        apply (div_le_iff₀ Np).mpr
        nlinarith only [mul_nonneg hN.le (show 0 ≤ (1/2:ℝ)-p by linarith),hx.le]
  have b2 : (N-k)*Real.log ((N-k)/(N-x)) ≤ 2 := by
    have G := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos Nk Nx)) Nk.le
    have eq : (N-k)*((N-k)/(N-x)-1) = (N-k)/(N-x)*δ := by dsimp [δ]; field_simp; ring
    rw [eq] at G
    have R : (N-k)/(N-x) ≤ 2 := by
      apply (div_le_iff₀ Nx).mpr
      linarith
    exact G.trans ((mul_le_mul_of_nonneg_right R δnon).trans (by dsimp [δ]; linarith))
  have split :
      (N-k)*Real.log ((N-k)/(N*(1-p))) -
      (N-x)*Real.log ((N-x)/(N*(1-p))) =
      (N-k)*Real.log ((N-k)/(N-x)) + δ*Real.log ((N-x)/(N*(1-p))) := by
    rw [Real.log_div Nk.ne' Np.ne',Real.log_div Nx.ne' Np.ne',Real.log_div Nk.ne' Nx.ne']
    dsimp [δ]
    ring
  have bd := (mul_le_mul_of_nonneg_left b1 δnon).trans (by simpa [δ] using round)
  rw [realRate_eq hN hp hp1,realRate_eq hN hp hp1]
  change k*Real.log (k/μ)+(N-k)*Real.log ((N-k)/(N*(1-p))) ≤
    x*Real.log (x/μ)+(N-x)*Real.log ((N-x)/(N*(1-p)))+δ*Real.log (μ/x)+3
  linarith only [a,split,b2,bd]

/-- Bound the potentially large rounding log by log(2+J) plus a constant.
J only bounds the old rate; it need not be the site rate itself. -/
theorem rounding_log_bound {N x δ p J : ℝ}
    (hN : 0 < N) (hx : 0 < x) (hδ : 0 ≤ δ) (δ1 : δ ≤ 1) (δx : δ ≤ x)
    (hp : 0 < p) (hp2 : p ≤ 1/2) (hmean : x ≤ N*p)
    (hJ : 0 ≤ J) (rate : realRate N x p ≤ J+1) :
    δ*Real.log ((N*p)/x) ≤ Real.log (2+J)+5 := by
  let μ := N*p
  have μp : 0 < μ := mul_pos hN hp
  have hp1 : p < 1 := by linarith
  have lQ : 0 ≤ Real.log (2+J) := Real.log_nonneg (by linarith)
  by_cases large : μ/2 ≤ x
  · have R : μ/x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
    have B := Real.log_le_log (div_pos μp hx) R
    have B2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    calc
      _ ≤ δ*Real.log 2 := mul_le_mul_of_nonneg_left B hδ
      _ ≤ 1*Real.log 2 := mul_le_mul_of_nonneg_right δ1 (Real.log_nonneg (by norm_num))
      _ ≤ _ := by linarith
  · have qbound : x/μ ≤ 1/2 := (div_le_iff₀ μp).mpr (by linarith)
    have Hsqrt : Real.sqrt (x/μ) ≤ 3/4 := by
      have A := Real.sqrt_le_sqrt qbound
      have B : Real.sqrt (1/2:ℝ) ≤ 3/4 := by
        have h := Real.sq_sqrt (by norm_num : 0 ≤ (1/2:ℝ))
        nlinarith [Real.sqrt_nonneg (1/2:ℝ)]
      exact A.trans B
    have lower := realRate_ge_sqrt hN hx hmean hp hp1
    change μ*(1-Real.sqrt (x/μ))^2 ≤ realRate N x p at lower
    have μbd : μ ≤ 16*(J+1) := by
      have K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ))
        (by linarith : (1/4:ℝ)≤1-Real.sqrt (x/μ)) 2) μp.le
      nlinarith only [K,lower,rate]
    have logμ : Real.log μ ≤ Real.log (2+J)+4 := by
      have l := Real.log_le_log μp (show μ ≤ 16*(2+J) by linarith)
      rw [Real.log_mul (by norm_num) (by linarith : 2+J ≠ 0),
        show (16:ℝ)=2^4 by norm_num,Real.log_pow] at l
      have B2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at l B2
      linarith
    have xpart : -(δ*Real.log x) ≤ 1 := by
      by_cases x1 : 1 ≤ x
      · linarith [mul_nonneg hδ (Real.log_nonneg x1)]
      · have lg := Real.log_nonpos hx.le (le_of_not_ge x1)
        have B := mul_le_mul_of_nonpos_right δx lg
        have K := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.2 hx)) hx.le
        rw [← inv_eq_one_div,Real.log_inv,mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at K
        linarith
    have μpart : δ*Real.log μ ≤ Real.log (2+J)+4 :=
      (mul_le_mul_of_nonneg_left logμ hδ).trans (by
        have := mul_le_mul_of_nonneg_right δ1 (by linarith : 0 ≤ Real.log (2+J)+4)
        linarith)
    change δ*Real.log (μ/x) ≤ _
    rw [Real.log_div μp.ne' hx.ne',mul_sub]
    linarith only [μpart,xpart]
end Vale.CompanionLarge
