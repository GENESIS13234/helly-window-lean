import Vale.WindowTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp transition window, conditional only on the stated probability inputs

All sample sizes and colour counts are naturals. The tail constants are uniform in
both parameters. This module does *not* assert the geometric/probabilistic tail
estimates as axioms: they are explicit hypotheses of the implication.
-/
namespace Vale.Window

open Filter
open scoped Topology

/-- The centre measured in samples per colour. -/
noncomputable def center (h t r : ℕ) : ℝ :=
  (h : ℝ) * Real.log r + (t : ℝ) * Real.log (Real.log r)

/-- The paper's rate at a sample size per colour `m`. -/
noncomputable def rate (h t r : ℕ) (m : ℝ) : ℝ :=
  (r : ℝ) * m ^ ((t : ℝ) / h) * Real.exp (-m / h)

/-- Rounded test index with fixed displacement `x` from the centre. -/
noncomputable def pivot (h t : ℕ) (x : ℝ) (r : ℕ) : ℕ :=
  ⌈(r : ℝ) * (center h t r + x)⌉₊

/-- The two *failure* bounds of Theorem 2. No upper bound on negative
log-success probability is assumed in the proof of the quantile theorem. -/
structure Tails (p : ℕ → ℕ → ℝ) (h t : ℕ) (C c m₀ : ℝ) : Prop where
  upper : ∀ r n : ℕ, 2 ≤ r → 0 < n → m₀ ≤ (n : ℝ) / r →
    1 - p r n ≤ C * rate h t r ((n : ℝ) / r)
  lower : ∀ r n : ℕ, 2 ≤ r → 0 < n → m₀ ≤ (n : ℝ) / r → (n : ℝ) / r ≤ r →
    (1 - Real.exp (-c * rate h t r ((n : ℝ) / r))) ^ h ≤ 1 - p r n

/-- Least positive sample size at or above the requested success probability. -/
def IsQuantile (p : ℕ → ℕ → ℝ) (r : ℕ) (ρ : ℝ) (n : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ρ ≤ p r k} n

/-- The rate profile is obtained as a genuine limit along the **integer** pivots;
the tested sample sizes also satisfy both tail restrictions eventually. -/
theorem pivot_limits (h t : ℕ) (hh : 0 < h) (x : ℝ) :
    Tendsto (fun r : ℕ => rate h t r ((pivot h t x r : ℝ) / r)) atTop
      (𝓝 ((h : ℝ) ^ ((t : ℝ) / h) * Real.exp (-x / h))) ∧
    Tendsto (fun r : ℕ => (pivot h t x r : ℝ) / r) atTop atTop ∧
    (∀ᶠ r : ℕ in atTop, (pivot h t x r : ℝ) / r ≤ r) ∧
    (∀ᶠ r : ℕ in atTop, (pivot h t x r : ℝ) < (r : ℝ) * (center h t r + x) + 1) := by
  let L (r : ℕ) : ℝ := Real.log r
  let b (r : ℕ) := center h t r + x
  let m (r : ℕ) : ℝ := (pivot h t x r : ℝ) / r
  let e (r : ℕ) := m r - b r
  have hr : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hr
  have hpos : 0 < (h : ℝ) := by exact_mod_cast hh
  have rpos := hr.eventually_gt_atTop (0 : ℝ)
  have Lpos := hL.eventually_gt_atTop (0 : ℝ)
  have logRatio : Tendsto (fun z : ℝ => Real.log z / z) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have bratio : Tendsto (fun r => b r / L r) atTop (𝓝 (h : ℝ)) := by
    have H := ((tendsto_const_nhds (x := (h : ℝ))).add
      ((tendsto_const_nhds (x := (t : ℝ))).mul (logRatio.comp hL))).add
        ((tendsto_const_nhds (x := x)).div_atTop hL)
    simp only [mul_zero, add_zero] at H
    refine H.congr' ?_
    filter_upwards [Lpos] with r hLr
    change (h : ℝ) + t * (Real.log (L r) / L r) + x / L r =
      ((h : ℝ) * L r + t * Real.log (L r) + x) / L r
    field_simp [hLr.ne']
  have btop : Tendsto b atTop atTop := by
    refine (hL.atTop_mul_pos hpos bratio).congr' ?_
    filter_upwards [Lpos] with r hLr
    change L r * (b r / L r) = b r
    field_simp
  have bpos := btop.eventually_gt_atTop (0 : ℝ)
  have ceilHi : ∀ᶠ r : ℕ in atTop, (pivot h t x r : ℝ) < (r : ℝ) * b r + 1 := by
    filter_upwards [rpos, bpos] with r hr' hb
    exact Nat.ceil_lt_add_one (mul_nonneg hr'.le hb.le)
  have e0 : Tendsto e atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr)
    · filter_upwards [rpos] with r hr'
      have H := Nat.le_ceil ((r : ℝ) * b r)
      change 0 ≤ (pivot h t x r : ℝ) / r - b r
      exact sub_nonneg.mpr ((le_div_iff₀ hr').mpr (by rw [mul_comm]; exact H))
    · filter_upwards [rpos, ceilHi] with r hr' hi
      change (pivot h t x r : ℝ) / r - b r ≤ 1 / r
      rw [sub_le_iff_le_add, div_le_iff₀ hr']
      have hinv : 1 / (r : ℝ) * r = 1 := by field_simp
      linarith only [hi.le, hinv]
  have mratio : Tendsto (fun r => m r / L r) atTop (𝓝 (h : ℝ)) := by
    have H := bratio.add (e0.div_atTop hL)
    simpa only [add_zero] using H.congr (fun r => (show b r / L r + e r / L r =
      m r / L r by dsimp [e]; ring))
  have mtop : Tendsto m atTop atTop := by
    refine (hL.atTop_mul_pos hpos mratio).congr' ?_
    filter_upwards [Lpos] with r hLr
    change L r * (m r / L r) = m r
    field_simp
  have msmall : Tendsto (fun r : ℕ => m r / r) atTop (𝓝 0) := by
    have H := mratio.mul (logRatio.comp hr)
    simp only [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [Lpos] with r hLr
    change m r / L r * (L r / r) = m r / r
    field_simp
  refine ⟨?_, mtop, ?_, ceilHi⟩
  · have powLim := mratio.rpow_const (p := (t : ℝ) / h) (.inl hpos.ne')
    have shiftLim := (((tendsto_const_nhds (x := x)).add e0).neg.div_const (h : ℝ)).rexp
    simp only [add_zero] at shiftLim
    refine (powLim.mul shiftLim).congr' ?_
    filter_upwards [rpos, Lpos, mtop.eventually_gt_atTop (0 : ℝ)] with r hr' hLr hm
    change (m r / L r) ^ ((t : ℝ) / h) * Real.exp (-(x + e r) / h) =
      (r : ℝ) * (m r) ^ ((t : ℝ) / h) * Real.exp (-m r / h)
    rw [Real.rpow_def_of_pos (div_pos hm hLr), Real.rpow_def_of_pos hm,
      Real.log_div hm.ne' hLr.ne', ← Real.exp_add]
    conv_rhs => lhs; lhs; rw [← Real.exp_log hr']
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    change (Real.log (m r) - Real.log (L r)) * ((t : ℝ) / h) +
      -(x + (m r - (((h : ℝ) * L r + t * Real.log (L r)) + x))) / h =
      L r + Real.log (m r) * ((t : ℝ) / h) + -m r / h
    field_simp
    ring
  · filter_upwards [rpos, msmall.eventually_lt_const zero_lt_one] with r hr' hsmall
    exact ((div_lt_one hr').mp hsmall).le

/-- A fixed positive rate value can be prescribed by choosing a fixed shift,
rather than requiring an unrounded real sample size. -/
private theorem chooseShift (h t : ℕ) (hh : 0 < h) (v : ℝ) (hv : 0 < v) :
    ∃ x : ℝ, (h : ℝ) ^ ((t : ℝ) / h) * Real.exp (-x / h) = v := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let a : ℝ := (h : ℝ) ^ ((t : ℝ) / h)
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  refine ⟨-(h : ℝ) * Real.log (v / a), ?_⟩
  change a * Real.exp (-(-(h : ℝ) * Real.log (v / a)) / h) = v
  have H : - (-(h : ℝ) * Real.log (v / a)) / h = Real.log (v / a) := by
    field_simp
  rw [H, Real.exp_log (div_pos hv ha)]
  field_simp

/-- Least-quantile attainment and the exact second-order centre, with one
uniform big-O constant for all sufficiently large colour counts. -/
theorem quantile_window_uniform {h t : ℕ} (hh : 0 < h)
    {C c m₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∀ p : ℕ → ℕ → ℝ,
      Tails p h t C c m₀ → Monotone (p r) → ∃ n : ℕ, IsQuantile p r ρ n ∧
      1 < n ∧ |(n : ℝ) - (r : ℝ) * center h t r| ≤ K * r := by
  classical
  let v : ℝ := (1 - ρ) / (2 * C)
  have hv : 0 < v := div_pos (sub_pos.mpr hρ') (by positivity)
  have Cv : C * v < 1 - ρ := by
    have he : C * v = (1 - ρ) / 2 := by dsimp [v]; field_simp
    linarith
  obtain ⟨x, hx⟩ := chooseShift h t hh v hv
  obtain ⟨limx, topx, _, ceilx⟩ := pivot_limits h t hh x
  rw [hx] at limx
  have hxP := ((tendsto_const_nhds (x := C)).mul limx).eventually_lt_const Cv
  have exp0 : Tendsto (fun z : ℝ => Real.exp (-c * z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have good : Tendsto (fun z : ℝ => (1 - Real.exp (-c * z)) ^ h) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub exp0).pow h
  obtain ⟨w, hw, hw'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (good.eventually_const_lt (show 1 - ρ < 1 by linarith))).exists
  obtain ⟨y, hy⟩ := chooseShift h t hh w hw
  obtain ⟨limy, topy, smally, _⟩ := pivot_limits h t hh y
  rw [hy] at limy
  have Hy := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := -c)).mul limy).rexp)).pow h
  have hyP := Hy.eventually_const_lt hw'
  refine ⟨|x| + |y| + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hxP, hyP, smally, ceilx,
    topx.eventually_ge_atTop m₀, topy.eventually_ge_atTop m₀,
    topx.eventually_gt_atTop (1 : ℝ), topy.eventually_gt_atTop (1 : ℝ)] with
    r hr hxu hyl hys hceil hxm hym hx1 hy1
  intro p T mono
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : 0 < (r : ℝ) := by linarith
  let nx := pivot h t x r
  let ny := pivot h t y r
  have nxp : 0 < nx := by
    by_contra! H
    have hz : nx = 0 := by omega
    change 1 < (nx : ℝ) / r at hx1
    norm_num [hz] at hx1
  have nyp : 0 < ny := by
    by_contra! H
    have hz : ny = 0 := by omega
    change 1 < (ny : ℝ) / r at hy1
    norm_num [hz] at hy1
  have sx : ρ ≤ p r nx := by linarith only [T.upper r nx hr nxp hxm, hxu]
  have sy : p r ny < ρ := by linarith only [T.lower r ny hr nyp hym hys, hyl]
  have ex : ∃ n : ℕ, 0 < n ∧ ρ ≤ p r n := ⟨nx, nxp, sx⟩
  let n := Nat.find ex
  have q : IsQuantile p r ρ n := ⟨Nat.find_spec ex, fun _ hk => Nat.find_min' ex hk⟩
  have nle : n ≤ nx := q.2 ⟨nxp, sx⟩
  have ngt : ny < n := by
    by_contra! H
    exact sy.not_ge (q.1.2.trans (mono H))
  refine ⟨n, q, by omega, abs_le.mpr ⟨?_, ?_⟩⟩
  · have lo := Nat.le_ceil ((r : ℝ) * (center h t r + y))
    change (r : ℝ) * (center h t r + y) ≤ (ny : ℝ) at lo
    have le : (ny : ℝ) ≤ n := Nat.cast_le.mpr ngt.le
    nlinarith only [lo, le, mul_nonneg (abs_nonneg x) hr0.le,
      mul_nonneg (show 0 ≤ |y| + y by linarith [neg_abs_le y]) hr0.le, hr1]
  · have hi : (n : ℝ) ≤ nx := Nat.cast_le.mpr nle
    change (nx : ℝ) < (r : ℝ) * (center h t r + x) + 1 at hceil
    nlinarith only [hi, hceil, mul_nonneg (sub_nonneg.mpr (le_abs_self x)) hr0.le,
      mul_nonneg (abs_nonneg y) hr0.le, hr1]

/-! Fixed-family specialization; the stronger uniform form above is used for the paper target. -/
theorem quantile_window {p : ℕ → ℕ → ℝ} {h t : ℕ} (hh : 0 < h)
    {C c m₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (T : Tails p h t C c m₀)
    (mono : ∀ r, 2 ≤ r → Monotone (p r))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∃ n : ℕ, IsQuantile p r ρ n ∧
      1 < n ∧ |(n : ℝ) - (r : ℝ) * center h t r| ≤ K * r := by
  obtain ⟨K, hK, H⟩ := quantile_window_uniform (h := h) (t := t) (m₀ := m₀) hh hC hc ρ hρ hρ'
  refine ⟨K, hK, ?_⟩
  filter_upwards [H, eventually_ge_atTop (2 : ℕ)] with r e hr
  exact e p T (mono r hr)

/-- The linear lower width follows from one-step append and bounded probabilities.
Both endpoints are the actual least positive indices, not merely bracket indices. -/
private theorem widthStep {p : ℕ → ℕ → ℝ} {h r n₁ n₂ : ℕ} {u v : ℝ}
    (hp : 0 < (h : ℝ)) (hr : 0 < (r : ℝ)) (huv : u < v)
    (bounds : ∀ n, 0 ≤ p r n)
    (append : ∀ n k, (1 - p r n) * (1 - (h : ℝ) / r)^k ≤ 1 - p r (n+k))
    (q₁ : IsQuantile p r u n₁) (q₂ : IsQuantile p r v n₂) (one : 1 < n₁) :
    ((v-u) / h) * r - 1 < (n₂ : ℝ) - n₁ := by
  have step (n : ℕ) : p r (n+1) ≤ p r n + (h : ℝ) / r := by
    have loss := append n 1
    rw [pow_one, mul_sub, mul_one] at loss
    have H := mul_nonneg (bounds n) (div_pos hp hr).le
    nlinarith only [loss, H]
  have many (n k : ℕ) : p r (n+k) ≤ p r n + (k : ℝ) * ((h : ℝ)/r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih, step (n+k)]
  have front : p r (n₁-1) < u := by
    by_contra! early
    have H := q₁.2 (show n₁-1 ∈ {k : ℕ | 0 < k ∧ u ≤ p r k} from ⟨by omega, early⟩)
    omega
  have order : n₁ ≤ n₂ := q₁.2 ⟨q₂.1.1, huv.le.trans q₂.1.2⟩
  have len : n₁-1 ≤ n₂ := by omega
  have diff := many (n₁-1) (n₂-(n₁-1))
  rw [Nat.add_sub_of_le len, Nat.cast_sub len, Nat.cast_sub (show 1 ≤ n₁ by omega),
    Nat.cast_one] at diff
  have leap : v-u < ((n₂ : ℝ) - (n₁-1)) * ((h : ℝ)/r) := by
    linarith only [diff, q₂.1.2, front]
  rw [← mul_div_assoc, lt_div_iff₀ hr] at leap
  rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hp]
  linarith only [leap]

/-- The full two-quantile Θ(r) width, with strictly positive uniform constants. -/
theorem quantile_width_uniform {h t : ℕ} (hh : 0 < h)
    {C c m₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ p : ℕ → ℕ → ℝ,
      Tails p h t C c m₀ → Monotone (p r) → (∀ n, 0 ≤ p r n) →
      (h < r → ∀ n k, (1-p r n)*(1 - (h : ℝ)/r)^k ≤ 1 - p r (n+k)) →
      ∃ n₁ n₂ : ℕ, IsQuantile p r u n₁ ∧ IsQuantile p r v n₂ ∧
      a * r ≤ (n₂ : ℝ) - n₁ ∧ (n₂ : ℝ) - n₁ ≤ b * r := by
  obtain ⟨K, hK, H⟩ := quantile_window_uniform (h := h) (t := t) (m₀ := m₀) hh hC hc u hu (huv.trans hv)
  obtain ⟨J, hJ, G⟩ := quantile_window_uniform (h := h) (t := t) (m₀ := m₀) hh hC hc v (hu.trans huv) hv
  let a := ((v-u)/(h : ℝ))/2
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  have ha : 0 < a := div_pos (div_pos (sub_pos.mpr huv) hp) (by norm_num)
  have hr : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨a, K+J, ha, add_pos hK hJ, ?_⟩
  filter_upwards [H, G, eventually_gt_atTop h, eventually_ge_atTop (2 : ℕ),
    hr.eventually_gt_atTop (0 : ℝ), hr.eventually_ge_atTop (1/a)] with r h1 h2 he hr2 hr0 hrA
  intro p T mono nonneg append
  obtain ⟨n₁, q₁, one, B₁⟩ := h1 p T mono
  obtain ⟨n₂, q₂, _, B₂⟩ := h2 p T mono
  have dl := widthStep hp hr0 huv nonneg (append he) q₁ q₂ one
  refine ⟨n₁, n₂, q₁, q₂, ?_, ?_⟩
  · have H₁ : 1 ≤ (r : ℝ)*a := (div_le_iff₀ ha).mp hrA
    have eq : (v-u)/(h : ℝ) = 2*a := by dsimp [a]; ring
    rw [eq] at dl
    nlinarith only [dl, H₁]
  · linarith only [(abs_le.mp B₁).1, (abs_le.mp B₂).2]


theorem quantile_width {p : ℕ → ℕ → ℝ} {h t : ℕ} (hh : 0 < h)
    {C c m₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (T : Tails p h t C c m₀)
    (mono : ∀ r, 2 ≤ r → Monotone (p r))
    (nonneg : ∀ r, 2 ≤ r → ∀ n, 0 ≤ p r n)
    (append : ∀ r, h < r → ∀ n k,
      (1 - p r n) * (1 - (h : ℝ) / r) ^ k ≤ 1 - p r (n+k))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∃ n₁ n₂ : ℕ,
      IsQuantile p r u n₁ ∧ IsQuantile p r v n₂ ∧
      a * r ≤ (n₂ : ℝ) - n₁ ∧ (n₂ : ℝ) - n₁ ≤ b * r := by
  obtain ⟨a, b, ha, hb, H⟩ := quantile_width_uniform (h := h) (t := t) (m₀ := m₀) hh hC hc hu huv hv
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [H, eventually_ge_atTop (2 : ℕ)] with r e hr
  exact e p T (mono r hr) (nonneg r hr) (append r)

open Finset

/-- The monotonicity used above is a theorem for the actual worst success
probability, by the injective split of a failing word into its prefix and last
colour. No Helly or topology assumption is needed for this direction. -/
theorem actual_probability {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) {t r : ℕ} (hr : 0 < r)
    (bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r))
    (fails : ∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℕ → ℝ)
    (worst : ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ)^n} (1-p n)) :
    Monotone p ∧ ∀ n, 0 ≤ p n := by
  classical
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    obtain ⟨P, hP⟩ := (worst (n+1)).1
    let P₀ (j : Fin n) := P j.castSucc
    let split := (Fin.snocEquiv (fun _ : Fin (n+1) => Fin r)).symm
    have prefix_bad (w : Fin (n+1) → Fin r) (hw : w ∈ bad (n+1) P) :
        (fun j : Fin n => w j.castSucc) ∈ bad n P₀ := by
      obtain ⟨D, hd, fail⟩ := (fails _ _ _).mp hw
      let D₀ := (univ : Finset (Fin n)).filter (fun i => i.castSucc ∈ D)
      have size : D₀.card ≤ D.card := card_le_card_of_injOn Fin.castSucc
        (fun _ hi => (mem_filter.mp hi).2) (Fin.castSucc_injective _).injOn
      apply (fails _ _ _).mpr
      refine ⟨D₀, size.trans hd, ?_⟩
      rintro ⟨x, hx, hx'⟩
      apply fail
      refine ⟨x, hx, fun a => convexHull_mono ?_ (hx' a)⟩
      rintro y ⟨j, hj, col, val⟩
      exact ⟨j.castSucc, fun hj' => hj (mem_filter.mpr ⟨mem_univ _, hj'⟩), col, val⟩
    have count : (bad (n+1) P).card ≤ r * (bad n P₀).card := by
      have le := card_le_card_of_injOn (⇑split) (s := bad (n+1) P)
        (t := (univ : Finset (Fin r)) ×ˢ bad n P₀)
        (fun w hw => mem_product.mpr ⟨mem_univ _, prefix_bad w hw⟩)
        split.injective.injOn
      simpa only [card_product, card_univ, Fintype.card_fin] using le
    have ge := (worst n).2 (show ((bad n P₀).card : ℝ) / (r : ℝ)^n ∈
      {q : ℝ | ∃ P, q = ((bad n P).card : ℝ)/(r : ℝ)^n} from ⟨P₀, rfl⟩)
    have one : 1-p (n+1) ≤ ((bad n P₀).card : ℝ)/(r : ℝ)^n := by
      rw [hP, pow_succ, div_le_div_iff₀ (mul_pos (pow_pos rp _) rp) (pow_pos rp _)]
      have cc : ((bad (n+1) P).card : ℝ) ≤ (r : ℝ) * (bad n P₀).card := by exact_mod_cast count
      nlinarith only [mul_le_mul_of_nonneg_right cc (pow_pos rp n).le]
    linarith only [one, ge]
  · intro n
    obtain ⟨P, he⟩ := (worst n).1
    have bound : (bad n P).card ≤ r^n := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using (bad n P).card_le_univ
    have H : 1-p n ≤ 1 := by
      rw [he, div_le_one (pow_pos rp _), ← Nat.cast_pow, Nat.cast_le]
      exact bound
    linarith

/-- The definition of genuine worst-case probability on each number of colours.
It is inhabited by `Vale.worstSuccessExists` for every positive colour count. -/
def IsActual {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    (t : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 0 < r →
    ∃ bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r),
    (∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y}) ∧
    ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ)^n} (1-p r n)

/-- Existence of an actual worst-case probability family, including infinite sets E. -/
theorem exists_actual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (t : ℕ) : ∃ p, IsActual E t p := by
  classical
  have H (r : ℕ) (hr : 0 < r) : ∃ p : ℕ → ℝ,
      ∃ bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r),
      (∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
        ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y}) ∧
      ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ)^n} (1-p n) := by
    obtain ⟨bad, fails, p, worst⟩ := Vale.worstSuccessExists E ne r t hr
    exact ⟨p, bad, fails, worst⟩
  refine ⟨fun r => if hr : 0 < r then Classical.choose (H r hr) else fun _ => 0, ?_⟩
  intro r hr
  simpa only [dite_eq_left hr] using Classical.choose_spec (H r hr)

/-- Append for the genuine probability, derived from finite Helly in the same form as the paper. -/
theorem actual_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : ℕ → ℕ → ℝ} (E : Set V) (ne : E.Nonempty) {h t : ℕ}
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ U ⊆ S, U.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ U, x ∈ F} h)
    (P : IsActual E t p) (r : ℕ) (hr : h < r) (n k : ℕ) :
    (1 - p r n) * (1 - (h : ℝ)/r)^k ≤ 1 - p r (n+k) := by
  obtain ⟨bad, fails, worst⟩ := P r (by omega)
  apply Vale.appendFailure E ne hr _ bad fails (p r) worst n k
  classical
  intro G cv miss
  let S : Finset (Set V) := univ.image G
  have cv' : ∀ F ∈ S, Convex ℝ F := by
    rintro F hF
    obtain ⟨a, _, rfl⟩ := mem_image.mp hF
    exact cv a
  have miss' : ¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F := by
    rintro ⟨x, hx, H⟩
    exact miss ⟨x, hx, fun a => H _ (mem_image_of_mem G (mem_univ a))⟩
  obtain ⟨U, incl, size, fail⟩ := helly.1 S cv' miss'
  have choose (F : ↥U) : ∃ a, G a = F.val := by
    obtain ⟨a, _, ha⟩ := mem_image.mp (incl F.property)
    exact ⟨a, ha⟩
  let f (F : ↥U) := (choose F).choose
  refine ⟨univ.image f, ?_, ?_⟩
  · exact card_image_le.trans (by simpa only [card_univ, Fintype.card_coe] using size)
  · rintro ⟨x, hx, all⟩
    apply fail
    refine ⟨x, hx, ?_⟩
    intro F hF
    let j : ↥U := ⟨F, hF⟩
    have eq : G (f j) = F := (choose j).choose_spec
    rw [← eq]
    exact all _ (mem_image_of_mem f (mem_univ j))

/-- Theorem 1 for the genuine worst-case probability, conditional on the
uniform estimates of Theorem 2. Monotonicity, append and quantile attainment
are no longer assumptions. -/
theorem actual_window_of_tails {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : ℕ → ℕ → ℝ} (E : Set V) (ne : E.Nonempty) {h t : ℕ} (hh : 0 < h)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ U ⊆ S, U.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ U, x ∈ F} h)
    (P : IsActual E t p) {C c m₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (T : Tails p h t C c m₀) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop,
      ∃ n : ℕ, IsQuantile p r ρ n ∧ 1 < n ∧
        |(n : ℝ) - (r : ℝ) * center h t r| ≤ K * r) ∧
    (∀ u v : ℝ, 0 < u → u < v → v < 1 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ r : ℕ in atTop, ∃ n₁ n₂ : ℕ, IsQuantile p r u n₁ ∧ IsQuantile p r v n₂ ∧
        a * r ≤ (n₂ : ℝ) - n₁ ∧ (n₂ : ℝ) - n₁ ≤ b * r) := by
  have prob (r : ℕ) (hr : 2 ≤ r) : Monotone (p r) ∧ ∀ n, 0 ≤ p r n := by
    have pos : 0 < r := by omega
    obtain ⟨bad, fails, worst⟩ := P r pos
    exact actual_probability E pos bad fails (p r) worst
  have app := actual_append E ne helly P
  exact ⟨quantile_window hh hC hc T (fun r hr => (prob r hr).1), fun _ _ =>
    quantile_width hh hC hc T (fun r hr => (prob r hr).1) (fun r hr => (prob r hr).2) app⟩


/-- The concrete family occurring in all three target declarations is a genuine
uniform-colouring probability, with the same finite bad words used above. -/
theorem target_actual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (t : ℕ) :
    IsActual E t (fun r n => windowWorst E r t n) := by
  intro r hr
  exact ⟨windowBad E r t, windowBad_spec E r t, fun n => windowWorst_spec E ne r t n hr⟩

private theorem target_mono {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (r t : ℕ) (hr : 0 < r) :
    Monotone (windowWorst E r t) ∧ ∀ n, 0 ≤ windowWorst E r t n := by
  obtain ⟨bad, spec, worst⟩ := target_actual E ne t r hr
  exact actual_probability E hr bad spec _ worst

/-- Constants are extracted *before* choosing either the vector space or set:
the universal quantifiers over these objects in the target cannot be swapped
with the quantifiers over the cutoff or O/Θ constants. -/
private theorem common_tails (T : WindowTheorem2Target) (h t : ℕ) (hh : 0 < h) :
    ∃ (C c m₀ : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
        Tails (fun r n => windowWorst E r t n) h t C c m₀ := by
  obtain ⟨m₀, C, c, d, _, hC, hc, _, H⟩ := T h t hh
  refine ⟨C, c, m₀, hC, hc, ?_⟩
  intro V _ _ _ E ne hE
  refine ⟨fun r n hr _ hm => ?_, fun r n hr _ hm hs => ?_⟩
  · exact (H V E ne hE r n hr hm).2.1
  · exact (H V E ne hE r n hr hm).2.2.2.1 hs


/-- If R ≥ 1 then the side condition m ≤ r in Theorem 2 holds
automatically once m is sufficiently large (depending only on h,t). -/
theorem rate_ge_one_domain (h t : ℕ) (hh : 0 < h) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℝ, M ≤ m → ∀ r : ℕ, 1 ≤ rate h t r m → m ≤ r := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let a : ℝ := (t : ℝ)/h
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+a) ((h : ℝ)⁻¹) (inv_pos.mpr hp)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (H.eventually_lt_const zero_lt_one)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro m hm r hR
  obtain ⟨hm1, hmM⟩ := max_le_iff.mp hm
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have small := hM m hmM
  rw [Real.rpow_add hm0, Real.rpow_one] at small
  have eq : -(h : ℝ)⁻¹*m = -m/h := by ring
  rw [eq] at small
  by_contra! lt
  have le := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right lt.le (Real.rpow_nonneg hm0.le a)) (Real.exp_pos (-m/h)).le
  exact (not_lt_of_ge hR) (le.trans_lt small)

/-- A sharp-order logarithmic lower bound follows from the paper's
failure lower bound uniformly over all R ≥ 1, including bounded R.
Lean's totalized log is never used at zero. -/
theorem log_lower_of_failure_lower (h : ℕ) (hh : 0 < h) (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ R p : ℝ, 1 ≤ R → 0 < p →
      (1-Real.exp (-c*R))^h ≤ 1-p → d*R ≤ -Real.log p := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let δ := (1-Real.exp (-c))^h
  have hδ : 0 < δ := pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))) _
  let A := max 1 (2 * Real.log h / c)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min (c/2) (δ/A), lt_min (by positivity) (div_pos hδ hA), ?_⟩
  intro R p hR pp lower
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  by_cases small : R ≤ A
  · have cmp : -c*R ≤ -c := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hR)]
    have H : δ ≤ (1-Real.exp (-c*R))^h := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr ((Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)).le))
      exact sub_le_sub_left (Real.exp_le_exp.mpr cmp) 1
    have scale : min (c/2) (δ/A) * R ≤ δ := by
      calc
        _ ≤ (δ/A)*R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
        _ ≤ (δ/A)*A := mul_le_mul_of_nonneg_left small (div_pos hδ hA).le
        _ = δ := by field_simp
    linarith only [scale, H, lower, Real.log_le_sub_one_of_pos pp]
  · have cap : 2*Real.log h ≤ R*c :=
      (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_of_not_ge small))
    have E1 : Real.exp (-c*R) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le hR0.le])
    have B := one_add_mul_le_pow (show -2 ≤ -Real.exp (-c*R) by linarith) h
    simp only [← sub_eq_add_neg] at B
    have bound : p ≤ (h : ℝ)*Real.exp (-c*R) := by
      linarith only [lower, B]
    have logs := Real.log_le_log pp bound
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at logs
    have sc := mul_le_mul_of_nonneg_right (min_le_left (c/2) (δ/A)) hR0.le
    nlinarith only [logs, cap, sc]

end Vale.Window
namespace Vale

/-- Exact target-to-target implication, including a cutoff and constants
uniform over all finite-dimensional ambient spaces and every E with Helly
number h. No append, monotonicity, attainment, or analytical hypotheses are
left beyond the precise, independently declared statement of Theorem 2. -/
theorem windowTheorem1_of_uniform_failure_bounds
    (T : ∀ h t : ℕ, 0 < h → ∃ (C c m₀ : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
        Window.Tails (fun r n => windowWorst E r t n) h t C c m₀) : WindowTheorem1Target := by
  have cent (h t r : ℕ) : (r : ℝ)*Window.center h t r = windowCenter h t r := by
    unfold Window.center windowCenter
    ring
  constructor
  · intro h t ρ hh hp hp'
    obtain ⟨C, c, m₀, hC, hc, tails⟩ := T h t hh
    obtain ⟨K, hK, e⟩ := Window.quantile_window_uniform (h := h) (t := t) (m₀ := m₀) hh hC hc ρ hp hp'
    obtain ⟨r₀, cutoff⟩ := Filter.eventually_atTop.1 e
    refine ⟨K, hK, max 2 r₀, le_max_left _ _, ?_⟩
    intro V _ _ _ E ne hE r hr
    have ⟨hr2, hr₀⟩ := max_le_iff.mp hr
    obtain ⟨n, q, _, B⟩ := cutoff r hr₀ _ (tails V E ne hE)
      (Window.target_mono E ne r t (by omega)).1
    exact ⟨n, q, (cent h t r) ▸ B⟩
  · intro h t u v hh hu huv hv
    obtain ⟨C, c, m₀, hC, hc, tails⟩ := T h t hh
    obtain ⟨a, b, ha, hb, e⟩ := Window.quantile_width_uniform (h := h) (t := t) (m₀ := m₀)
      hh hC hc hu huv hv
    obtain ⟨r₀, cutoff⟩ := Filter.eventually_atTop.1 e
    refine ⟨a, b, ha, hb, max 2 r₀, le_max_left _ _, ?_⟩
    intro V _ _ _ E ne hE r hr
    have ⟨hr2, hr₀⟩ := max_le_iff.mp hr
    have P := Window.target_mono E ne r t (by omega)
    exact cutoff r hr₀ _ (tails V E ne hE) P.1 P.2
      (Window.actual_append E ne hE (Window.target_actual E ne t) r)

/-- Matching the source's independent derivation: the two failure inequalities
are enough, even if their individual cutoffs were obtained separately and
the rare-success upper bound has not been established. -/
theorem windowTheorem1_of_failure_bounds
    (upper : ∀ h t : ℕ, 0 < h → ∃ M C : ℝ, 0 < C ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h → ∀ r n : ℕ, 2 ≤ r →
          M ≤ (n : ℝ)/r → 1-windowWorst E r t n ≤ C*windowRate h t r n)
    (lower : ∀ h t : ℕ, 0 < h → ∃ M c : ℝ, 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h → ∀ r n : ℕ, 2 ≤ r →
          M ≤ (n : ℝ)/r → (n : ℝ)/r ≤ r →
            (1-Real.exp (-c*windowRate h t r n))^h ≤ 1-windowWorst E r t n) :
    WindowTheorem1Target := by
  apply windowTheorem1_of_uniform_failure_bounds
  intro h t hh
  obtain ⟨U, C, hC, up⟩ := upper h t hh
  obtain ⟨L, c, hc, lo⟩ := lower h t hh
  refine ⟨C, c, max U L, hC, hc, ?_⟩
  intro V _ _ _ E ne hE
  exact ⟨fun r n hr _ hm => up V E ne hE r n hr ((le_max_left _ _).trans hm),
      fun r n hr _ hm => lo V E ne hE r n hr ((le_max_right _ _).trans hm)⟩

/-- The literal implication between the repository's two exact main targets. -/
theorem windowTheorem1_of_theorem2 : WindowTheorem2Target → WindowTheorem1Target :=
  fun T => windowTheorem1_of_uniform_failure_bounds (Window.common_tails T)

/-- The three substantive probability inequalities (with positivity) imply the
**whole exact** Theorem 2 target, including its rare-success consequence.
No constant here depends on E, V, r, or n. -/
theorem windowTheorem2_of_three
    (H : ∀ h t : ℕ, 0 < h → ∃ m₀ C c : ℝ, 0 < m₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n : ℝ)/r →
        let p := windowWorst E r t n
        let R := windowRate h t r n
        0 < p ∧ 1-p ≤ C*R ∧ -Real.log p ≤ C*R ∧
          ((n : ℝ)/r ≤ (r : ℝ) → (1-Real.exp (-c*R))^h ≤ 1-p)) :
    WindowTheorem2Target := by
  intro h t hh
  obtain ⟨m₀, C, c, hm₀, hC, hc, T⟩ := H h t hh
  obtain ⟨M, _, side⟩ := Window.rate_ge_one_domain h t hh
  obtain ⟨d, hd, loglow⟩ := Window.log_lower_of_failure_lower h hh c hc
  refine ⟨max m₀ M, C, c, d, hm₀.trans_le (le_max_left _ _), hC, hc, hd, ?_⟩
  intro V _ _ _ E ne hE r n hr hm
  obtain ⟨m₁, m₂⟩ := max_le_iff.mp hm
  obtain ⟨pp, up, logUp, lo⟩ := T V E ne hE r n hr m₁
  refine ⟨pp, up, logUp, lo, ?_⟩
  intro hR
  exact loglow _ _ hR pp (lo (side _ m₂ r hR))

end Vale
