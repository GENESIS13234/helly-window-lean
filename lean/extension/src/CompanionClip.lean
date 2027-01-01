import CompanionRateRound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Vale.CompanionUpper
open Vale.CompanionLarge
open scoped BigOperators

noncomputable def optV (N b x : ℝ) : ℝ := (b-1)*x/(N-x)
noncomputable def clipV (N b x Q : ℝ) : ℝ := max (optV N b x) (1/Q)
noncomputable def clipLambda (N b x Q : ℝ) : ℝ := -Real.log (clipV N b x Q)

theorem relative_rate_nonneg {N x p : ℝ} (hN : 0 < N)
    (hx : 0 ≤ x) (hxN : x < N) (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ realRate N x p := by
  rw [realRate_eq hN hp hp1]
  rcases hx.eq_or_lt with e | xp
  · rw [← e,zero_mul,zero_add,sub_zero]
    apply mul_nonneg hN.le
    apply Real.log_nonneg
    apply (le_div_iff₀ (mul_pos hN (sub_pos.2 hp1))).mpr
    nlinarith only [mul_nonneg hN.le hp.le]
  · have H := log_sum_two xp (sub_pos.2 hxN)
      (mul_pos hN hp) (mul_pos hN (sub_pos.2 hp1))
    rw [show x+(N-x)=N by ring,show N*p+N*(1-p)=N by ring,
      div_self hN.ne',Real.log_one,mul_zero] at H
    exact H

/-- Exact difference between the manuscript rate and a Chernoff tilt,
as a second Bernoulli divergence. This also holds when x=0. -/
theorem rate_score_gap {N b x v : ℝ} (hN : 0 < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hxN : x < N) (hv : 0 < v) :
    realRate N x (1/b) - (eta b (-Real.log v)*(N/b) + x*Real.log v) =
      realRate N x (v/(b-1+v)) := by
  have bp : 0 < b := by linarith
  have b1 : 0 < b-1 := by linarith
  have denp : 0 < b-1+v := by positivity
  have p : 0 < 1/b := by positivity
  have p1 : 1/b < 1 := (div_lt_iff₀ bp).mpr (by linarith)
  have q : 0 < v/(b-1+v) := div_pos hv denp
  have q1 : v/(b-1+v) < 1 := (div_lt_iff₀ denp).mpr (by linarith)
  let u := (b-1+v)/b
  have up : 0 < u := div_pos denp bp
  have eU : 1-(1-Real.exp (-(-Real.log v)))/b = u := by
    rw [neg_neg,Real.exp_log hv]
    dsimp [u]
    field_simp
    <;> ring
  have en : eta b (-Real.log v)*(N/b) = -N*Real.log u := by
    rw [eta,eU]
    field_simp
    <;> ring
  have one : N*(1-v/(b-1+v)) = (N*(1-1/b))/u := by
    dsimp [u]
    field_simp
    <;> ring
  have first : N*(v/(b-1+v)) = (N*(1/b))*v/u := by
    dsimp [u]
    field_simp
  have logf : x*Real.log (x/(N*(v/(b-1+v)))) =
        x*Real.log (x/(N*(1/b))) + x*Real.log u - x*Real.log v := by
    rw [first]
    rcases hx.eq_or_lt with e | xp
    · simp [← e]
    · rw [Real.log_div xp.ne' (div_pos (mul_pos (mul_pos hN p) hv) up).ne',
        Real.log_div (mul_pos (mul_pos hN p) hv).ne' up.ne',
        Real.log_mul (mul_pos hN p).ne' hv.ne',
        Real.log_div xp.ne' (mul_pos hN p).ne']
      ring
  have logg : (N-x)*Real.log ((N-x)/(N*(1-v/(b-1+v)))) =
        (N-x)*Real.log ((N-x)/(N*(1-1/b))) + (N-x)*Real.log u := by
    rw [one,Real.log_div (sub_pos.2 hxN).ne' (div_pos (mul_pos hN (sub_pos.2 p1)) up).ne',
      Real.log_div (mul_pos hN (sub_pos.2 p1)).ne' up.ne',
      Real.log_div (sub_pos.2 hxN).ne' (mul_pos hN (sub_pos.2 p1)).ne']
    ring
  rw [en,realRate_eq hN p p1,realRate_eq hN q q1,logf,logg]
  ring

/-- A weaker explicit constant than the manuscript's intermediate inequality,
still uniform and sufficient to bound the cost of clipping. -/
theorem small_x_rate_ge {N b x : ℝ} (hN : 0 < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hxhalf : x ≤ (N/b)/2) :
    (N/b)/16 ≤ realRate N x (1/b) := by
  have bp : 0 < b := by linarith
  have p : 0 < 1/b := by positivity
  have p1 : 1/b < 1 := (div_lt_iff₀ bp).mpr (by linarith)
  have mpos : 0 < N/b := div_pos hN bp
  have m_eq : N*(1/b)=N/b := by ring
  rcases hx.eq_or_lt with eq | xp
  · rw [←eq,realRate_eq hN p p1,zero_mul,zero_add,sub_zero]
    have logbd := Real.one_sub_inv_le_log_of_pos
      (div_pos hN (mul_pos hN (sub_pos.2 p1)))
    have term : 1-(N/(N*(1-1/b)))⁻¹ = 1/b := by field_simp; ring
    rw [term] at logbd
    calc
      _ ≤ N/b := by linarith
      _ = N*(1/b) := m_eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left logbd hN.le
  · have hxm : x ≤ N*(1/b) := by rw [m_eq]; linarith
    have K := realRate_ge_sqrt hN xp hxm p p1
    rw [m_eq] at K
    have zle : x/(N/b) ≤ 1/2 := (div_le_iff₀ mpos).mpr (by linarith)
    have hznon : 0 ≤ x/(N/b) := by positivity
    have sq := Real.sq_sqrt hznon
    have z := Real.sqrt_nonneg (x/(N/b))
    have sz : Real.sqrt (x/(N/b)) ≤ 3/4 := by
      by_contra! h
      nlinarith only [sq,zle,mul_pos (show 0 < Real.sqrt (x/(N/b))-3/4 by linarith)
        (show 0 < Real.sqrt (x/(N/b))+3/4 by linarith)]
    have lower : (1/4:ℝ)^2 ≤ (1-Real.sqrt (x/(N/b)))^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith only [mul_le_mul_of_nonneg_left lower mpos.le,K]



/-- Optimal positive tilt gives the exact Bernoulli rate; at x=0 its
zero-success endpoint is interpreted without log singularities. -/
theorem optimal_score_identity {N b x : ℝ} (hN : 0 < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hxN : x < N) :
    realRate N x (1/b) =
      -N*Real.log ((b-1+optV N b x)/b) + x*Real.log (optV N b x) := by
  have bp : 0 < b := by linarith
  have b1 : 0 < b-1 := by linarith
  have p : 0 < 1/b := by positivity
  have p1 : 1/b < 1 := (div_lt_iff₀ bp).mpr (by linarith)
  rcases hx.eq_or_lt with e | xp
  · rw [←e,realRate_eq hN p p1]
    simp only [zero_mul,zero_add,sub_zero,optV,mul_zero,zero_div,add_zero]
    have e1 : (b-1)/b=1-1/b := by field_simp
    have e2 : N/(N*(1-1/b))=(1-1/b)⁻¹ := by field_simp
    rw [e1,e2,Real.log_inv]
    ring
  · let v := optV N b x
    have vp : 0 < v := div_pos (mul_pos b1 xp) (sub_pos.2 hxN)
    have eq : v/(b-1+v)=x/N := by
      have den : b-1+v=(b-1)*N/(N-x) := by
        dsimp [v,optV]
        field_simp [(sub_pos.2 hxN).ne']
        ring
      rw [den]
      dsimp [v,optV]
      field_simp [b1.ne',(sub_pos.2 hxN).ne',hN.ne']
    have q : 0 < x/N := by positivity
    have q1 : x/N < 1 := (div_lt_iff₀ hN).mpr (by simpa using hxN)
    have rz : realRate N x (x/N)=0 := by
      rw [realRate_eq hN q q1]
      have a : N*(x/N)=x := by field_simp
      have b' : N*(1-x/N)=N-x := by field_simp
      rw [a,b',div_self xp.ne',div_self (sub_pos.2 hxN).ne',Real.log_one,mul_zero,mul_zero,add_zero]
    have H := rate_score_gap hN hb hx hxN vp
    rw [eq,rz,sub_eq_zero] at H
    have eU : 1-(1-Real.exp (-(-Real.log v)))/b = (b-1+v)/b := by
      rw [neg_neg,Real.exp_log vp]; field_simp; ring
    have en : eta b (-Real.log v)*(N/b) = -N*Real.log ((b-1+v)/b) := by
      rw [eta,eU]; field_simp
    rw [en] at H
    exact H

/-- Exact clipped tilt identity and additive-loss bound, equationally
identical to the clipping lam in the companion's equation (clip).
Constants are explicit and uniform in N,b,x; Q=2+J. -/
theorem rate_clipping {N b x : ℝ} (hN : 0 < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hxm : x ≤ N/b)
    (hJ : 2 ≤ realRate N x (1/b)) :
    let J := realRate N x (1/b)
    let Q := 2+J
    let lam := clipLambda N b x Q
    0 ≤ lam ∧ lam ≤ Real.log Q ∧
      J-32 ≤ eta b lam*(N/b)-lam*x ∧ eta b lam*(N/b)-lam*x ≤ J := by
  let J := realRate N x (1/b)
  let Q := 2+J
  let v₀ := optV N b x
  let v := clipV N b x Q
  let lam := clipLambda N b x Q
  have Q4 : 4 ≤ Q := by dsimp [Q,J]; linarith
  have Qpos : 0 < Q := by linarith
  have bp : 0 < b := by linarith
  have b1 : 0 < b-1 := by linarith
  have mpos : 0 < N/b := div_pos hN bp
  have xm2 : x ≤ N/2 := hxm.trans (div_le_div_of_nonneg_left hN.le (by norm_num) hb)
  have hxN : x < N := by linarith
  have Nx : 0 < N-x := sub_pos.2 hxN
  have bx : b*x ≤ N := by
    have H := (le_div_iff₀ bp).mp hxm
    linarith only [H]
  have v₀non : 0 ≤ v₀ := by unfold v₀ optV; positivity
  have v₀one : v₀ ≤ 1 := by
    unfold v₀ optV
    apply (div_le_iff₀ Nx).mpr
    nlinarith only [bx]
  have vp : 0 < v := (one_div_pos.mpr Qpos).trans_le (le_max_right _ _)
  have v1 : v ≤ 1 := max_le v₀one ((div_le_iff₀ Qpos).mpr (by linarith))
  have vl : v₀ ≤ v := le_max_left _ _
  have lamnon : 0 ≤ lam := neg_nonneg.mpr (Real.log_nonpos vp.le v1)
  have lambd : lam ≤ Real.log Q := by
    have H : Real.log (1/Q) ≤ Real.log v :=
      Real.log_le_log (one_div_pos.mpr Qpos) (le_max_right v₀ (1/Q))
    rw [one_div,Real.log_inv] at H
    change -Real.log v ≤ _
    linarith only [H]
  have vden : 0 < b-1+v := by linarith
  have v₀den : 0 < b-1+v₀ := by linarith
  have up : 0 < (b-1+v)/b := div_pos vden bp
  have u₀p : 0 < (b-1+v₀)/b := div_pos v₀den bp
  let S := eta b lam*(N/b)-lam*x
  have gap : J-S = realRate N x (v/(b-1+v)) := by
    have H := rate_score_gap hN hb hx hxN vp
    change realRate N x (1/b) - (eta b (-Real.log v)*(N/b)-(-Real.log v)*x) = _
    linarith only [H]
  have upper : S ≤ J := by
    have D := relative_rate_nonneg hN hx hxN (div_pos vp vden)
      ((div_lt_iff₀ vden).mpr (by linarith))
    linarith only [gap,D]
  have Jopt := optimal_score_identity hN hb hx hxN
  have eU : 1-(1-Real.exp (-lam))/b = (b-1+v)/b := by
    change 1-(1-Real.exp (-(-Real.log v)))/b = _
    rw [neg_neg,Real.exp_log vp]; field_simp; ring
  have en : eta b lam*(N/b) = -N*Real.log ((b-1+v)/b) := by
    rw [eta,eU]; field_simp
  have S_eq : S = -N*Real.log ((b-1+v)/b)+x*Real.log v := by
    dsimp [S]; rw [en]; change _ - (-Real.log v)*x = _; ring
  have J_eq : J = -N*Real.log ((b-1+v₀)/b) + x*Real.log v₀ := Jopt
  have closeness : J-32 ≤ S := by
    by_cases H : 1/Q ≤ v₀
    · have veq : v=v₀ := max_eq_left H
      rw [S_eq,J_eq,veq]; linarith
    · have Hv : v=1/Q := max_eq_right (le_of_not_ge H)
      have hxQ : (b-1)*x ≤ N/Q := by
        have h := (div_le_iff₀ Nx).mp (le_of_not_ge H : v₀ ≤ 1/Q)
        have h' : (1/Q)*(N-x) ≤ N/Q := by
          calc
            _ ≤ (1/Q)*N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = _ := by ring
        exact h.trans h'
      have hxhalf : x ≤ (N/b)/2 := by
        have R : x ≤ (N/Q)/(b-1) := (le_div_iff₀ b1).mpr (by linarith only [hxQ])
        have R' : (N/Q)/(b-1) ≤ (N/b)/2 := by
          rw [div_div,div_div]
          apply div_le_div_of_nonneg_left hN.le (by positivity)
          nlinarith only [mul_nonneg (sub_nonneg.2 Q4) b1.le,hb]
        exact R.trans R'
      have mJ : N/b ≤ 16*J := by
        have h := small_x_rate_ge hN hb hx hxhalf
        linarith only [h]
      have term : x*Real.log v₀ ≤ x*Real.log v := by
        rcases hx.eq_or_lt with e | xp
        · simp [←e]
        · have vp₀ : 0 < v₀ := div_pos (mul_pos b1 xp) Nx
          exact mul_le_mul_of_nonneg_left (Real.log_le_log vp₀ vl) hx
      have logd : Real.log ((b-1+v)/b)-Real.log ((b-1+v₀)/b) ≤ v/(b-1) := by
        rw [←Real.log_div up.ne' u₀p.ne']
        have e : ((b-1+v)/b)/((b-1+v₀)/b)-1=(v-v₀)/(b-1+v₀) := by
          field_simp; ring
        have K := Real.log_le_sub_one_of_pos (div_pos up u₀p)
        refine K.trans ?_
        rw [e]
        exact (div_le_div_of_nonneg_left (sub_nonneg.2 vl) b1 (by linarith)).trans
          (div_le_div_of_nonneg_right (by linarith) b1.le)
      have bound : N*(v/(b-1)) ≤ 32 := by
        have R : N*(v/(b-1)) ≤ 2*(N/b)/Q := by
          rw [Hv]
          have R' : N*(1/Q/(b-1)) ≤ N*(2/b/Q) := by
            apply mul_le_mul_of_nonneg_left _ hN.le
            rw [div_div,div_div,div_le_div_iff₀ (mul_pos Qpos b1) (mul_pos bp Qpos)]
            nlinarith only [mul_nonneg (sub_nonneg.2 hb) Qpos.le]
          exact R'.trans_eq (by ring)
        apply R.trans
        apply (div_le_iff₀ Qpos).mpr
        dsimp [Q]
        linarith only [mJ]
      rw [J_eq,S_eq]
      linarith only [bound,mul_le_mul_of_nonneg_left logd hN.le,term]
  exact ⟨lamnon,lambd,closeness,upper⟩



/-- The reciprocal clipping variable is exactly the paper's stated
min(log optimal odds, log Q), with its t=0 endpoint. -/
theorem clipLambda_formula {N b x Q : ℝ} (hN : x < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hQ : 0 < Q) :
    clipLambda N b x Q =
      if x=0 then Real.log Q else
        min (Real.log ((N-x)/((b-1)*x))) (Real.log Q) := by
  have b1 : 0 < b-1 := by linarith
  by_cases h : x=0
  · rw [if_pos h]
    simp only [h,clipLambda,clipV,optV,mul_zero,zero_div,one_div]
    rw [max_eq_right (inv_nonneg.mpr hQ.le),Real.log_inv,neg_neg]
  · rw [if_neg h]
    have xp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    have vp : 0 < optV N b x := div_pos (mul_pos b1 xp) (sub_pos.2 hN)
    have vEq : (N-x)/((b-1)*x)=(optV N b x)⁻¹ := by unfold optV; rw [inv_div]
    rw [vEq,Real.log_inv,clipLambda,clipV]
    by_cases hle : optV N b x ≤ 1/Q
    · rw [max_eq_right hle,one_div,Real.log_inv,neg_neg,min_eq_right]
      have H := Real.log_le_log vp hle
      rw [one_div,Real.log_inv] at H
      linarith
    · have hv := le_of_not_ge hle
      rw [max_eq_left hv,min_eq_left]
      have H := Real.log_le_log (one_div_pos.mpr hQ) hv
      rw [one_div,Real.log_inv] at H
      linarith

/-- The manuscript's exact natural-parameter equation (clip).
The source defines t≤n/r, J=nD(t/n||1/r), Q=2+J. -/
theorem natural_rate_clipping {n r t : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (ht : (t:ℝ) ≤ Vale.Companion.mean n r)
    (hJ : 2 ≤ Vale.Companion.rate n r t) :
    let J := Vale.Companion.rate n r t
    let Q := Vale.Companion.Q n r t
    let lam := if t=0 then Real.log Q else
       min (Real.log (((n:ℝ)-t)/(((r:ℝ)-1)*t))) (Real.log Q)
    0 ≤ lam ∧ lam ≤ Real.log Q ∧
      J-32 ≤ eta (r:ℝ) lam * Vale.Companion.mean n r-lam*t ∧
      eta (r:ℝ) lam * Vale.Companion.mean n r-lam*t ≤ J := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have tN : (t:ℝ) < n := by
    have H : Vale.Companion.mean n r ≤ (n:ℝ)/2 :=
      div_le_div_of_nonneg_left np.le (by norm_num) r2
    linarith only [ht.trans H,np]
  have rate_eq : realRate (n:ℝ) (t:ℝ) (1/(r:ℝ))=Vale.Companion.rate n r t :=
    (rate_bernoulliKL hn hr).symm
  have Qp : 0 < Vale.Companion.Q n r t := by unfold Vale.Companion.Q; linarith
  have H := rate_clipping np r2 (Nat.cast_nonneg t) ht (rate_eq.symm ▸ hJ)
  dsimp only at H
  rw [rate_eq,←show Vale.Companion.Q n r t=2+Vale.Companion.rate n r t from rfl] at H
  have e := clipLambda_formula tN r2 (Nat.cast_nonneg t) Qp
  rw [e] at H
  simpa only [Nat.cast_eq_zero,Vale.Companion.mean] using H

/-- Elementary eta estimates (nonnegative, at most 2 and at most lam,
at least 1-exp(-lam), and quadratically close to lam).
No asymptotics or derivative estimates are used. -/
theorem eta_bounds {b lam : ℝ} (hb : 2 ≤ b) (hl : 0 ≤ lam) :
    0 ≤ eta b lam ∧ eta b lam ≤ 2 ∧ eta b lam ≤ lam ∧
      1-Real.exp (-lam) ≤ eta b lam ∧ lam-eta b lam ≤ lam^2 := by
  have bp : 0 < b := by linarith
  let z := Real.exp (-lam)
  let u := 1-(1-z)/b
  have zp : 0 < z := Real.exp_pos _
  have z1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhalf : (1/2:ℝ) ≤ u := by
    dsimp [u]
    have H : (1-z)/b ≤ 1/2 := (div_le_iff₀ bp).mpr (by linarith)
    linarith only [H]
  have up : 0 < u := by linarith
  have u1 : u ≤ 1 := sub_le_self _ (div_nonneg (sub_nonneg.2 z1) bp.le)
  have eta_eq : eta b lam = -b*Real.log u := rfl
  have enon : 0 ≤ eta b lam := by
    rw [eta_eq]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr bp.le) (Real.log_nonpos up.le u1)
  have elo : 1-z ≤ eta b lam := by
    have h := Real.log_le_sub_one_of_pos up
    have H := mul_le_mul_of_nonneg_left h bp.le
    have eu : b*(u-1)=z-1 := by dsimp [u]; field_simp; ring
    rw [eu] at H
    rw [eta_eq]
    linarith only [H]
  have ehi : eta b lam ≤ 2 := by
    have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos up) bp.le
    have e : b*(u-1)=-(1-z) := by dsimp [u]; field_simp; ring
    have eq : b*(1-u⁻¹)=-(1-z)/u := by
      calc
        _ = b*(u-1)/u := by field_simp [up.ne']
        _ = _ := by rw [e]
    rw [eq,neg_div] at H
    have R : (1-z)/u ≤ 2 := (div_le_iff₀ up).mpr (by linarith)
    rw [eta_eq]
    linarith only [H,R]
  have convex := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-lam))
    (show 0 ≤ 1-1/b from sub_nonneg.mpr ((div_le_iff₀ bp).mpr (by linarith)))
    (show 0 ≤ 1/b by positivity) (show (1-1/b)+(1/b)=1 by ring)
  have expbd : Real.exp (-lam/b) ≤ u := by
    have e1 : (1-1/b)*0 + (1/b)*(-lam)= -lam/b := by ring
    have e2 : (1-1/b)*Real.exp 0 + (1/b)*Real.exp (-lam)=u := by
      dsimp [u,z]; rw [Real.exp_zero]; ring
    simp only [smul_eq_mul] at convex
    rw [e1,e2] at convex
    exact convex
  have elam : eta b lam ≤ lam := by
    have H := Real.log_le_log (Real.exp_pos _) expbd
    rw [Real.log_exp] at H
    have B := mul_le_mul_of_nonneg_left H bp.le
    have eq : b*(-lam/b)= -lam := by field_simp
    rw [eq] at B
    rw [eta_eq]
    linarith only [B]
  have zbd : z ≤ (1+lam)⁻¹ := by
    rw [show z=(Real.exp lam)⁻¹ from Real.exp_neg _]
    exact inv_anti₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp lam)
  have eerr : lam-eta b lam ≤ lam^2 := by
    have H : lam-1+z ≤ lam-1+(1+lam)⁻¹ := by linarith only [zbd]
    have eq : lam-1+(1+lam)⁻¹ = lam^2/(1+lam) := by field_simp; ring
    rw [eq] at H
    have B := div_le_self (sq_nonneg lam) (show 1 ≤ 1+lam by linarith)
    linarith only [elo,H,B]
  exact ⟨enon,ehi,elam,elo,eerr⟩

/-- The eta coefficient decreases with b (pilot/block comparison). -/
theorem eta_antitone {b₁ b₂ lam : ℝ} (hb₁ : 2 ≤ b₁) (hb : b₁ ≤ b₂)
    (hl : 0 ≤ lam) : eta b₂ lam ≤ eta b₁ lam := by
  have p₁ : 0 < b₁ := by linarith
  have p₂ : 0 < b₂ := p₁.trans_le hb
  let z := Real.exp (-lam)
  let u₁ := 1-(1-z)/b₁
  let u₂ := 1-(1-z)/b₂
  have zp : 0 < z := Real.exp_pos _
  have up : 0 < u₁ := by
    dsimp [u₁]; have H := (div_lt_iff₀ p₁).mpr (by linarith : 1-z < 1*b₁)
    linarith only [H]
  let a := b₁/b₂
  have an : 0 ≤ a := by positivity
  have ah : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ p₂).mpr (by linarith))
  have C := strictConcaveOn_log_Ioi.concaveOn.2
    (show u₁ ∈ Set.Ioi (0:ℝ) from up) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    an ah (show a+(1-a)=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at C
  have eq : a*u₁+(1-a)=u₂ := by dsimp [a,u₁,u₂]; field_simp; ring
  rw [eq] at C
  have H := mul_le_mul_of_nonneg_left C p₂.le
  have eq2 : b₂*(a*Real.log u₁)=b₁*Real.log u₁ := by dsimp [a]; field_simp
  rw [eq2] at H
  change -b₂*Real.log u₂ ≤ -b₁*Real.log u₁
  linarith only [H]



/-- Squared excess bounded by the divergence; the constant 4 is sufficient
for the manuscript's uniform size estimates. Includes x=0. -/
theorem excess_sq_rate {N b x : ℝ} (hN : 0 < N) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hxm : x ≤ N/b) :
    (N/b-x)^2 ≤ 4*(N/b)*realRate N x (1/b) := by
  have bp : 0 < b := by linarith
  let m := N/b
  have mp : 0 < m := div_pos hN bp
  have p : 0 < 1/b := by positivity
  have p1 : 1/b < 1 := (div_lt_iff₀ bp).mpr (by linarith)
  have m_eq : N*(1/b)=m := by dsimp [m]; ring
  change (m-x)^2 ≤ 4*m*realRate N x (1/b)
  rcases hx.eq_or_lt with eq | xp
  · rw [←eq,realRate_eq hN p p1,zero_mul,zero_add,sub_zero]
    have logbd := Real.one_sub_inv_le_log_of_pos
      (div_pos hN (mul_pos hN (sub_pos.2 p1)))
    have term : 1-(N/(N*(1-1/b)))⁻¹ = 1/b := by field_simp; ring
    rw [term] at logbd
    have H := mul_le_mul_of_nonneg_left logbd hN.le
    rw [m_eq] at H
    have H' := mul_le_mul_of_nonneg_left H mp.le
    simp only [sub_zero]
    nlinarith only [H',sq_nonneg m]
  · have hxm' : x ≤ N*(1/b) := by rw [m_eq]; exact hxm
    have K := realRate_ge_sqrt hN xp hxm' p p1
    rw [m_eq] at K
    let y := Real.sqrt (x/m)
    have yp : 0 ≤ y := Real.sqrt_nonneg _
    have y1 : y ≤ 1 := by
      have D : x/m ≤ 1 := (div_le_iff₀ mp).mpr (by simpa [m] using hxm)
      simpa [y] using Real.sqrt_le_sqrt D
    have yi : y^2=x/m := Real.sq_sqrt (by positivity)
    have xy : m*y^2=x := by rw [yi]; field_simp
    have sx : m-x ≤ 2*m*(1-y) := by
      have H := mul_nonneg mp.le (sq_nonneg (1-y))
      nlinarith only [H,xy]
    have S := pow_le_pow_left₀ (show 0 ≤ m-x from sub_nonneg.2 hxm) sx 2
    calc
      _ ≤ (2*m*(1-y))^2 := S
      _ = 4*m*(m*(1-y)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left K (by positivity)

/-- The clipped tilt is bounded in the small-excess branch by 4s/m.
Together with the universal log Q cap, this covers the two regimes. -/
theorem lambda_small_excess {N r x Q : ℝ}
    (hN : 0 < N) (hr : 2 ≤ r) (hx : 0 ≤ x) (hxm : x ≤ N/r)
    (hxhalf : (N/r)/2 ≤ x) (hQ : 0 < Q) :
    clipLambda N r x Q ≤ 4*(N/r-x)/(N/r) := by
  have rp : 0 < r := by linarith
  let m := N/r
  have mp : 0 < m := div_pos hN rp
  have r1 : 0 < r-1 := by linarith
  have xp : 0 < x := by linarith
  have hxN : x < N := by
    have H : m ≤ N/2 := div_le_div_of_nonneg_left hN.le (by norm_num) hr
    linarith only [hxm.trans H,hN]
  have optp : 0 < optV N r x := by unfold optV; positivity
  have logbd := Real.log_le_log optp (le_max_left (optV N r x) (1/Q))
  have h : clipLambda N r x Q ≤ Real.log ((optV N r x)⁻¹) := by
    rw [Real.log_inv]
    change -Real.log (max (optV N r x) (1/Q)) ≤ _
    linarith only [logbd]
  have optinv : (optV N r x)⁻¹=(N-x)/((r-1)*x) := by unfold optV; rw [inv_div]
  rw [optinv] at h
  refine h.trans ((Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hxN) (mul_pos r1 xp))).trans ?_)
  let s := m-x
  have sn : 0 ≤ s := sub_nonneg.2 hxm
  have e : (N-x)/((r-1)*x)-1 = r*s/((r-1)*x) := by
    dsimp [s,m]; field_simp; ring
  rw [e]
  have denom : 0 < (r-1)*x := mul_pos r1 xp
  have B : (1/4:ℝ)*r*m ≤ (r-1)*x := by
    have R1 := mul_le_mul_of_nonneg_right (show r/2 ≤ r-1 by linarith) xp.le
    have R2 := mul_le_mul_of_nonneg_left hxhalf (show 0 ≤ r/2 by positivity)
    nlinarith only [R1,R2]
  apply (div_le_div_iff₀ denom mp).mpr
  have H := mul_le_mul_of_nonneg_right B sn
  nlinarith only [H]

/-- All three uniform size controls used in the manuscript's equation
(size). The harmless factor (1+log Q), equivalent to log Q when Q≥4,
is used to simplify constants. Valid for every pilot/block b≥2. -/
theorem clipped_size_bounds {N r x b : ℝ} (hN : 0 < N) (hr : 2 ≤ r)
    (hb : 2 ≤ b) (hx : 0 ≤ x) (hxm : x ≤ N/r)
    (hJ : 2 ≤ realRate N x (1/r)) :
    let m := N/r
    let J := realRate N x (1/r)
    let Q := 2+J
    let lam := clipLambda N r x Q
    eta b lam*Real.sqrt m ≤ 8*Real.sqrt J ∧
    lam*Real.sqrt m ≤ 8*Real.sqrt J*(1+Real.log Q) ∧
    0 ≤ (lam-eta b lam)*m ∧
    (lam-eta b lam)*m ≤ 64*J*(1+Real.log Q) := by
  let m := N/r
  let J := realRate N x (1/r)
  let Q := 2+J
  let lam := clipLambda N r x Q
  have rp : 0 < r := by linarith
  have mp : 0 < m := div_pos hN rp
  have Jp : 0 < J := by dsimp [J]; linarith
  have Qp : 0 < Q := by dsimp [Q]; linarith
  have logn : 0 ≤ Real.log Q := Real.log_nonneg (by dsimp [Q]; linarith)
  have H := rate_clipping hN hr hx hxm hJ
  dsimp only at H
  have ln : 0 ≤ lam := H.1
  have lbd : lam ≤ Real.log Q := H.2.1
  obtain ⟨en,e2,el,_,err⟩ := eta_bounds hb ln
  have errnon : 0 ≤ (lam-eta b lam)*m := mul_nonneg (sub_nonneg.2 el) mp.le
  have sqM := Real.sq_sqrt mp.le
  have sqJ := Real.sq_sqrt Jp.le
  have sm := Real.sqrt_nonneg m
  have sj := Real.sqrt_nonneg J
  change eta b lam*Real.sqrt m ≤ 8*Real.sqrt J ∧
    lam*Real.sqrt m ≤ 8*Real.sqrt J*(1+Real.log Q) ∧
    0 ≤ (lam-eta b lam)*m ∧
    (lam-eta b lam)*m ≤ 64*J*(1+Real.log Q)
  by_cases small : x ≤ m/2
  · have mJ : m ≤ 16*J := by
      have h := small_x_rate_ge hN hr hx small
      change m/16 ≤ J at h
      linarith only [h]
    have sqrtbd : Real.sqrt m ≤ 4*Real.sqrt J := by
      by_contra! h
      nlinarith only [mJ,sqM,sqJ,mul_pos (show 0 < Real.sqrt m-4*Real.sqrt J by linarith)
        (show 0 < Real.sqrt m+4*Real.sqrt J by linarith)]
    have b1 := (mul_le_mul_of_nonneg_right e2 sm).trans (mul_le_mul_of_nonneg_left sqrtbd (by norm_num))
    have b2 : lam*Real.sqrt m ≤ Real.log Q*(4*Real.sqrt J) :=
      (mul_le_mul_of_nonneg_right lbd sm).trans (mul_le_mul_of_nonneg_left sqrtbd logn)
    have b3 : (lam-eta b lam)*m ≤ Real.log Q*(16*J) :=
      (mul_le_mul_of_nonneg_right (show lam-eta b lam ≤ Real.log Q by linarith) mp.le).trans
      (mul_le_mul_of_nonneg_left mJ logn)
    refine ⟨by linarith only [b1],?_,errnon,?_⟩
    · nlinarith only [b2,mul_nonneg sj logn,sj]
    · nlinarith only [b3,mul_nonneg Jp.le logn,Jp.le]
  · have L := lambda_small_excess hN hr hx hxm (le_of_not_ge small) Qp
    change lam ≤ 4*(m-x)/m at L
    have X := excess_sq_rate hN hr hx hxm
    change (m-x)^2 ≤ 4*m*J at X
    have S : lam^2*m ≤ 64*J := by
      calc
        _ ≤ (4*(m-x)/m)^2*m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ln L 2) mp.le
        _ = 16*((m-x)^2/m) := by field_simp; ring
        _ ≤ 16*(4*J) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply (div_le_iff₀ mp).mpr
          nlinarith only [X]
        _ = _ := by ring
    have sqrtL : lam*Real.sqrt m ≤ 8*Real.sqrt J := by
      have eq : (lam*Real.sqrt m)^2=lam^2*m := by rw [mul_pow,sqM]
      have q : (lam*Real.sqrt m)^2 ≤ 64*J := eq ▸ S
      by_contra! h
      nlinarith only [q,sqJ,mul_pos (sub_pos.2 h)
        (show 0 < lam*Real.sqrt m+8*Real.sqrt J by
          have := mul_nonneg ln sm
          linarith)]
    have etaL := (mul_le_mul_of_nonneg_right el sm).trans sqrtL
    have errL := (mul_le_mul_of_nonneg_right err mp.le).trans S
    refine ⟨etaL,?_,errnon,?_⟩
    · nlinarith only [sqrtL,mul_nonneg sj logn]
    · nlinarith only [errL,mul_nonneg Jp.le logn]




/-- J≤2m on the lower-tail side, following from the exact chi-square
domination of Bernoulli entropy. -/
theorem rate_upper_mean {N r x : ℝ} (hN : 0 < N) (hr : 2 ≤ r)
    (hx : 0 ≤ x) (hxm : x ≤ N/r) : realRate N x (1/r) ≤ 2*(N/r) := by
  have rp : 0 < r := by linarith
  let p := 1/r
  let u := x/N
  have pp : 0 < p := by positivity
  have p2 : p ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
  have p1 : p < 1 := by linarith
  have un : 0 ≤ u := by positivity
  have up : u ≤ p := by
    apply (div_le_iff₀ hN).mpr
    simpa [p,div_eq_mul_inv,mul_comm] using hxm
  have b := bernoulliKL_le_chisq un (up.trans p1.le) pp p1
  have sq : (u-p)^2 ≤ p^2 := by nlinarith only [mul_nonneg un (show 0 ≤ 2*p-u by linarith)]
  have divbd : p^2/(p*(1-p)) ≤ 2*p := by
    apply (div_le_iff₀ (mul_pos pp (sub_pos.2 p1))).mpr
    have E := mul_nonneg (sq_nonneg p) (show 0 ≤ 1-2*p by linarith)
    nlinarith only [E]
  calc
    _ = N*bernoulliKL u p := rfl
    _ ≤ N*((u-p)^2/(p*(1-p))) := mul_le_mul_of_nonneg_left b hN.le
    _ ≤ N*(p^2/(p*(1-p))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sq (by positivity)) hN.le
    _ ≤ N*(2*p) := mul_le_mul_of_nonneg_left divbd hN.le
    _ = _ := by dsimp [p]; ring

/-- Literal natural-parameter sizing estimates of equation (size) with
explicit constants independent of all parameters and of b≥2. -/
theorem natural_clipped_size_bounds {n r t : ℕ} {b : ℝ} (hn : 0 < n) (hr : 2 ≤ r)
    (hb : 2 ≤ b) (ht : (t:ℝ) ≤ Vale.Companion.mean n r)
    (hJ : 2 ≤ Vale.Companion.rate n r t) :
    let J := Vale.Companion.rate n r t
    let Q := Vale.Companion.Q n r t
    let m := Vale.Companion.mean n r
    let lam := if t=0 then Real.log Q else
         min (Real.log (((n:ℝ)-t)/(((r:ℝ)-1)*t))) (Real.log Q)
    eta b lam*Real.sqrt m ≤ 8*Real.sqrt J ∧
    lam*Real.sqrt m ≤ 24*Real.sqrt J*Real.log Q ∧
    0 ≤ (lam-eta b lam)*m ∧
    (lam-eta b lam)*m ≤ 192*J*Real.log Q := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have tN : (t:ℝ) < n := by
    have H : Vale.Companion.mean n r ≤ (n:ℝ)/2 :=
      div_le_div_of_nonneg_left np.le (by norm_num) r2
    linarith only [ht.trans H,np]
  have rate_eq : realRate (n:ℝ) (t:ℝ) (1/(r:ℝ))=Vale.Companion.rate n r t :=
    (rate_bernoulliKL hn hr).symm
  let J := Vale.Companion.rate n r t
  let Q := Vale.Companion.Q n r t
  let m := Vale.Companion.mean n r
  let lam := clipLambda (n:ℝ) (r:ℝ) (t:ℝ) Q
  have Q4 : 4 ≤ Q := by dsimp [Q,Vale.Companion.Q]; linarith
  have Qp : 0 < Q := by linarith
  have Qlo : (1/4:ℝ) ≥ Q⁻¹ := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) Q4
  have loglo := Real.one_sub_inv_le_log_of_pos Qp
  have log1 : 1+Real.log Q ≤ 3*Real.log Q := by linarith only [Qlo,loglo]
  have H := clipped_size_bounds np r2 hb (Nat.cast_nonneg t) ht (rate_eq.symm ▸ hJ)
  dsimp only at H
  rw [rate_eq,←show Vale.Companion.Q n r t=2+Vale.Companion.rate n r t from rfl] at H
  have H' : eta b lam*Real.sqrt m ≤ 8*Real.sqrt J ∧
      lam*Real.sqrt m ≤ 24*Real.sqrt J*Real.log Q ∧
      0 ≤ (lam-eta b lam)*m ∧
      (lam-eta b lam)*m ≤ 192*J*Real.log Q := by
    refine ⟨H.1,H.2.1.trans ?_,H.2.2.1,H.2.2.2.trans ?_⟩
    · have B := mul_le_mul_of_nonneg_left log1
        (show 0 ≤ 8*Real.sqrt J by positivity)
      exact B.trans_eq (by ring)
    · have B := mul_le_mul_of_nonneg_left log1
        (show 0 ≤ 64*J by dsimp [J]; linarith)
      exact B.trans_eq (by ring)
  change _
  dsimp only [lam] at H'
  rw [clipLambda_formula tN r2 (Nat.cast_nonneg t) Qp] at H'
  simpa only [Nat.cast_eq_zero] using H'

end Vale.CompanionUpper
