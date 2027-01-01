import CompanionLarge

/-! Additional work toward the companion's uniform one-vertex estimate. -/
namespace Vale.CompanionLarge

/-- Elementary squared Hellinger lower bound for the Poisson-rate part
of the Bernoulli divergence.  Here 0<q≤p<1. -/
theorem kl_ge_sqrt {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp1 : p < 1) :
    p * (1-Real.sqrt (q/p))^2 ≤ bernoulliKL q p := by
  have hp := hq.trans_le hqp
  have hq1 := hqp.trans_lt hp1
  let y := q/p
  let x := Real.sqrt y
  have ypos : 0 < y := div_pos hq hp
  have y1 : y ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hqp)
  have xp : 0 < x := Real.sqrt_pos.2 ypos
  have x1 : x ≤ 1 := by simpa [x,y] using Real.sqrt_le_sqrt y1
  have xx : x^2 = y := Real.sq_sqrt ypos.le
  have xy : p*x^2 = q := by rw [xx]; dsimp [y]; field_simp
  have hlog : Real.log y = 2*Real.log x := by
    rw [← xx,Real.log_pow]
    norm_num
  have T : (1-q)*Real.log ((1-q)/(1-p)) ≥ p-q := by
    have A := Real.one_sub_inv_le_log_of_pos (div_pos (sub_pos.2 hq1) (sub_pos.2 hp1))
    rw [inv_div] at A
    have B := mul_le_mul_of_nonneg_left A (sub_nonneg.2 hq1.le)
    have e : (1-q)*(1-(1-p)/(1-q)) = p-q := by
      field_simp
      ring
    rwa [e] at B
  have hxlog := Real.one_sub_inv_le_log_of_pos xp
  have logb := mul_le_mul_of_nonneg_left hxlog (show 0 ≤ 2*q by positivity)
  have qx : q*x⁻¹ = p*x := by
    rw [← xy]
    field_simp
  have hlb : q*Real.log (q/p) ≥ 2*q-2*p*x := by
    change q*Real.log y ≥ _
    rw [hlog]
    rw [mul_sub,mul_one,show 2*q*x⁻¹=2*(q*x⁻¹) by ring,qx] at logb
    linarith
  unfold bernoulliKL
  nlinarith only [T,hlb,xy]

/-- The optimal tilted log-odds correction is controlled by relative
entropy, uniformly even for tiny q/p and at q=p. This explicit constant
replaces the endpoint-continuity estimate in the manuscript. -/
theorem tilted_logodds_square {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp2 : p ≤ 1/2) :
    q*(Real.log (p*(1-q)/(q*(1-p))))^2 ≤ 16*bernoulliKL q p := by
  have hp := hq.trans_le hqp
  have hp1 : p < 1 := by linarith
  have hq1 := hqp.trans_lt hp1
  let y := q/p
  let x := Real.sqrt y
  let L := Real.log (p*(1-q)/(q*(1-p)))
  have ypos : 0 < y := div_pos hq hp
  have y1 : y ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hqp)
  have xp : 0 < x := Real.sqrt_pos.2 ypos
  have x1 : x ≤ 1 := by simpa [x,y] using Real.sqrt_le_sqrt y1
  have xx : x^2 = y := Real.sq_sqrt ypos.le
  have xy : p*x^2 = q := by rw [xx]; dsimp [y]; field_simp
  have hsplit : L = -2*Real.log x + Real.log ((1-q)/(1-p)) := by
    have hlog : Real.log y = 2*Real.log x := by
      rw [←xx,Real.log_pow]
      norm_num
    have eq : p*(1-q)/(q*(1-p)) = y⁻¹*((1-q)/(1-p)) := by
      dsimp [y]
      field_simp
    dsimp [L]
    rw [eq,Real.log_mul (inv_ne_zero ypos.ne') (div_pos (sub_pos.2 hq1) (sub_pos.2 hp1)).ne',
      Real.log_inv,hlog]
    ring
  have Lnon : 0 ≤ L := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (mul_pos hq (sub_pos.2 hp1))).mpr
    nlinarith only [hqp]
  have term1 : x*(-2*Real.log x) ≤ 2*(1-x) := by
    have S := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos xp) xp.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ xp.ne'] at S
    linarith
  have term2 : Real.log ((1-q)/(1-p)) ≤ 1-y := by
    calc
      _ ≤ (1-q)/(1-p)-1 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hq1) (sub_pos.2 hp1))
      _ = (p-q)/(1-p) := by field_simp [(sub_pos.2 hp1).ne']; ring
      _ ≤ (p-q)/p := div_le_div_of_nonneg_left (sub_nonneg.2 hqp) hp (by linarith)
      _ = _ := by dsimp [y]; field_simp
  have term2x : x*Real.log ((1-q)/(1-p)) ≤ 2*(1-x) := by
    have A := mul_le_mul_of_nonneg_left term2 xp.le
    have B : x*(1-y) ≤ (1-y) := mul_le_of_le_one_left (sub_nonneg.2 y1) x1
    have C : 1-y ≤ 2*(1-x) := by rw [←xx]; nlinarith [sq_nonneg (1-x)]
    exact A.trans (B.trans C)
  have hXL : x*L ≤ 4*(1-x) := by rw [hsplit,mul_add]; linarith
  have hXL₀ : 0 ≤ x*L := mul_nonneg xp.le Lnon
  have q1 : q*L^2 ≤ p*(4*(1-x))^2 := by
    calc
      _ = p*(x*L)^2 := by rw [mul_pow,←mul_assoc,xy]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXL₀ hXL _) hp.le
  have lb := kl_ge_sqrt hq hqp hp1
  change p*(1-x)^2 ≤ bernoulliKL q p at lb
  change q*L^2 ≤ _
  nlinarith only [q1,lb]

/-- Uniform cost of likelihood tilt over the manuscript's short integer
interval.  The natural parameters are used only through q=k/N. -/
theorem tilt_window_cost {N k : ℕ} (hk : 0 < k) {p v : ℝ}
    (hqp : (k:ℝ)/N ≤ p) (hp2 : p ≤ 1/2) (hN : 0 < N)
    (hv : 0 ≤ v)
    (width : v^2 ≤ (k:ℝ)/(1+(N:ℝ)*bernoulliKL ((k:ℝ)/N) p)) :
    v*Real.log (p*(1-(k:ℝ)/N)/(((k:ℝ)/N)*(1-p))) ≤ 4 := by
  let q := (k:ℝ)/N
  let B := (N:ℝ)*bernoulliKL q p
  let L := Real.log (p*(1-q)/(q*(1-p)))
  have Np : 0 < (N:ℝ) := by exact_mod_cast hN
  have qp : 0 < q := div_pos (by exact_mod_cast hk) Np
  have hp : 0 < p := qp.trans_le hqp
  have hp1 : p < 1 := by linarith
  have q1 : q < 1 := hqp.trans_lt hp1
  have Bnon : 0 ≤ B := by
    apply mul_nonneg Np.le
    exact (mul_nonneg hp.le (sq_nonneg _)).trans (kl_ge_sqrt qp hqp hp1)
  have Lnon : 0 ≤ L := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (mul_pos qp (sub_pos.2 hp1))).mpr
    nlinarith only [hqp]
  have B1 : 0 < 1+B := by linarith
  have H := mul_le_mul_of_nonneg_left (tilted_logodds_square qp hqp hp2) Np.le
  have hNq : (N:ℝ)*q = k := by dsimp [q]; field_simp
  have bnd : (k:ℝ)*L^2 ≤ 16*B := by
    have eq : (N:ℝ)*(q*L^2)=(k:ℝ)*L^2 := by rw [←mul_assoc,hNq]
    change (N:ℝ)*(q*L^2) ≤ (N:ℝ)*(16*bernoulliKL q p) at H
    rw [eq] at H
    dsimp [B]; linarith
  change v^2 ≤ (k:ℝ)/(1+B) at width
  have sq : (v*L)^2 ≤ 16 := by
    rw [mul_pow]
    calc
      _ ≤ ((k:ℝ)/(1+B))*L^2 := mul_le_mul_of_nonneg_right width (sq_nonneg _)
      _ = ((k:ℝ)*L^2)/(1+B) := by ring
      _ ≤ (16*B)/(1+B) := div_le_div_of_nonneg_right bnd B1.le
      _ ≤ 16 := (div_le_iff₀ B1).mpr (by linarith)
  change v*L ≤ _
  nlinarith [mul_nonneg hv Lnon]

end Vale.CompanionLarge
