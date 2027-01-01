import CompanionThresholdLimits

namespace Vale.Companion
open Filter
open scoped Topology

/-- Probability and logarithmic statements follow from the exact same LD
inequalities. Positivity and strict upper bound precede the logarithms. -/
theorem abstract_rateRegimes {L J p : ℕ → ℝ} (a : ℕ) (ha : 0<a)
    {C θ : ℝ} (Cpos : 0<C) (hθ : 0<θ) (hl : Tendsto L atTop atTop)
    (hj : Tendsto (fun r => J r/L r) atTop (𝓝 θ))
    (bound : ∀ᶠ r in atTop,
      let R := Real.exp (L r-J r/(a:ℝ))
      let Q := 2+J r
      0<p r ∧ 0<Q ∧
        Q^(-C)*min R (R^a) ≤ -Real.log (p r) ∧
        -Real.log (p r) ≤ Q^C*min R (R^a)) :
    (∀ᶠ r in atTop, 0<p r ∧ p r<1) ∧
    (θ<(a:ℝ) → Tendsto (fun r => Real.log (-Real.log (p r))/L r) atTop (𝓝 (1-θ/a))) ∧
    ((a:ℝ)<θ → Tendsto (fun r => Real.log (1-p r)/L r) atTop (𝓝 ((a:ℝ)-θ))) := by
  have ap : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have sign : ∀ᶠ r in atTop, 0<p r ∧ 0<(-Real.log (p r)) ∧ p r<1 := by
    filter_upwards [bound] with r h
    dsimp at h
    have pos : 0 < (2+J r)^(-C)*min (Real.exp (L r-J r/a)) (Real.exp (L r-J r/a)^a) :=
      mul_pos (Real.rpow_pos_of_pos h.2.1 _) (lt_min (Real.exp_pos _) (pow_pos (Real.exp_pos _) _))
    have neg := pos.trans_le h.2.2.1
    have p1 : p r<1 := by
      rw [←Real.exp_log h.1,←Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact ⟨h.1,neg,p1⟩
  have slog := log_shift_ratio_zero hl hθ hj
  have ℓratio : Tendsto (fun r => (L r-J r/(a:ℝ))/L r) atTop (𝓝 (1-θ/(a:ℝ))) := by
    have H := (tendsto_const_nhds (x := (1:ℝ))).sub (hj.div_const (a:ℝ))
    apply H.congr'
    filter_upwards [hl.eventually_gt_atTop 0] with r lr
    field_simp [lr.ne',ap.ne']
  have scaled (k : ℝ) :
      Tendsto (fun r => (k*(L r-J r/(a:ℝ)) + C*Real.log (2+J r))/L r)
        atTop (𝓝 (k*(1-θ/a))) ∧
      Tendsto (fun r => (k*(L r-J r/(a:ℝ)) - C*Real.log (2+J r))/L r)
        atTop (𝓝 (k*(1-θ/a))) := by
    constructor
    · simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using
        (ℓratio.const_mul k).add (slog.const_mul C)
    · simpa only [sub_div,mul_div_assoc,mul_zero,sub_zero] using
        (ℓratio.const_mul k).sub (slog.const_mul C)
  have logSandwich {k : ℝ} (choose : ∀ᶠ r in atTop,
      min (Real.exp (L r-J r/a)) (Real.exp (L r-J r/a)^a) =
        Real.exp (k*(L r-J r/a))) :
      Tendsto (fun r => Real.log (-Real.log (p r))/L r) atTop (𝓝 (k*(1-θ/a))) := by
    obtain ⟨H,Lw⟩ := scaled k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' Lw H ?_ ?_
    · filter_upwards [bound,choose,sign,hl.eventually_gt_atTop 0] with r b q s lr
      dsimp at b
      rw [q] at b
      apply div_le_div_of_nonneg_right _ lr.le
      have lm := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos b.2.1 _) (Real.exp_pos _)) b.2.2.1
      rw [Real.log_mul (Real.rpow_pos_of_pos b.2.1 _).ne' (Real.exp_pos _).ne',
        Real.log_rpow b.2.1,Real.log_exp] at lm
      linarith
    · filter_upwards [bound,choose,sign,hl.eventually_gt_atTop 0] with r b q s lr
      dsimp at b
      rw [q] at b
      apply div_le_div_of_nonneg_right _ lr.le
      have lm := Real.log_le_log s.2.1 b.2.2.2
      rw [Real.log_mul (Real.rpow_pos_of_pos b.2.1 _).ne' (Real.exp_pos _).ne',
        Real.log_rpow b.2.1,Real.log_exp] at lm
      linarith
  refine ⟨sign.mono (fun r h => ⟨h.1,h.2.2⟩),?_,?_⟩
  · intro th
    have pos : 0<1-θ/(a:ℝ) := by rw [sub_pos,div_lt_one ap]; exact th
    have choose : ∀ᶠ r in atTop,
        min (Real.exp (L r-J r/a)) (Real.exp (L r-J r/a)^a) =
          Real.exp (1*(L r-J r/a)) := by
      filter_upwards [ℓratio.eventually_const_lt pos,hl.eventually_gt_atTop 0] with r H lr
      have b : 0≤L r-J r/(a:ℝ) := (div_pos_iff.mp H).resolve_right (fun h => lr.not_gt h.2) |>.1.le
      have R1 : 1≤Real.exp (L r-J r/(a:ℝ)) := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr b
      rw [one_mul,min_eq_left (by simpa using pow_le_pow_right₀ R1 (Nat.one_le_of_lt ha))]
    simpa only [one_mul] using logSandwich choose
  · intro th
    have neg : 1-θ/(a:ℝ)<0 := by rw [sub_neg,lt_div_iff₀ ap,one_mul]; exact th
    have choose : ∀ᶠ r in atTop,
        min (Real.exp (L r-J r/a)) (Real.exp (L r-J r/a)^a) =
          Real.exp ((a:ℝ)*(L r-J r/a)) := by
      filter_upwards [ℓratio.eventually_lt_const neg,hl.eventually_gt_atTop 0] with r H lr
      have b : L r-J r/(a:ℝ) ≤ 0 := by
        by_contra! p
        exact H.not_gt (div_pos p lr)
      have R1 : Real.exp (L r-J r/a)≤1 := Real.exp_le_one_iff.mpr b
      rw [min_eq_right (by simpa using pow_le_pow_of_le_one (Real.exp_pos _).le R1 (Nat.one_le_of_lt ha))]
      rw [←Real.exp_nat_mul]
    have main := logSandwich choose
    have E : (a:ℝ)*(1-θ/a) = (a:ℝ)-θ := by field_simp
    rw [E] at main
    have logx : Tendsto (fun r => Real.log (-Real.log (p r))) atTop atBot := by
      let w := ((a:ℝ)-θ)/2
      have wn : w<0 := by dsimp [w]; linarith
      have ratio := main.eventually_lt_const (show (a:ℝ)-θ<w by dsimp [w]; linarith)
      apply tendsto_atBot.2
      intro v
      filter_upwards [ratio,hl.eventually_gt_atTop 0,hl.eventually_ge_atTop (v/w)] with r h lr b
      have B := (div_lt_iff₀ lr).mp h
      have C := mul_le_mul_of_nonpos_left b wn.le
      rw [show w*(v/w)=v by field_simp [wn.ne]] at C
      linarith only [B,C]
    have small : Tendsto (fun r => -Real.log (p r)) atTop (𝓝 0) := by
      apply (Real.tendsto_exp_atBot.comp logx).congr'
      filter_upwards [sign] with r h
      exact Real.exp_log h.2.1
    have logDiff : ∀ᶠ r in atTop,
      Real.log (-Real.log (p r))-Real.log 2 ≤ Real.log (1-p r) ∧
      Real.log (1-p r) ≤ Real.log (-Real.log (p r)) := by
      filter_upwards [sign,small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with r h s
      let x := -Real.log (p r)
      have xp : 0<x := h.2.1
      have x1 : x≤1 := s.le
      have pe : p r = Real.exp (-x) := by simp [x,Real.exp_log h.1]
      have ub : 1-p r≤x := by rw [pe]; linarith [Real.add_one_le_exp (-x)]
      have e : 1+x≤Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
      have up : p r≤1/(1+x) := by
        rw [pe,Real.exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) e
      have lb : x/2 ≤ 1-p r := by
        have D := (le_div_iff₀ (show 0<1+x by linarith)).mp up
        nlinarith [mul_nonneg (show 0≤1-x by linarith) (sub_nonneg.mpr h.2.2.le)]
      have x2 := Real.log_le_log (show 0<x/2 by positivity) lb
      rw [Real.log_div xp.ne' (by norm_num : (2:ℝ)≠0)] at x2
      exact ⟨x2,Real.log_le_log (sub_pos.mpr h.2.2) ub⟩
    have error : Tendsto (fun r => Real.log 2/L r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    have lower := main.sub error
    simp only [sub_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower main
    · filter_upwards [logDiff,hl.eventually_gt_atTop 0] with r h lr
      rw [←sub_div]
      exact div_le_div_of_nonneg_right h.1 lr.le
    · filter_upwards [logDiff,hl.eventually_gt_atTop 0] with r h lr
      exact div_le_div_of_nonneg_right h.2 lr.le

end Vale.Companion
