import CompanionTargets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Vale.Companion
open Filter
open scoped Topology

private noncomputable def entropyPiece (u : ℝ) := u * Real.log u - u + 1

private theorem entropyDeriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt entropyPiece (Real.log u) u := by
  unfold entropyPiece
  convert (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u)).add_const 1 using 1
  · rfl
  · simp only [id_eq,one_mul,mul_inv_cancel₀ hu.ne']
    ring

private theorem polyDerivative (c x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^2/(2*c)) ((x-1)/c) x := by
  convert (((hasDerivAt_id x).sub_const 1).pow 2).div_const (2*c) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide, pow_one, mul_one]
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring

private theorem monoOnInterval {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) : MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro x hx
    exact (h x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(h x (interior_subset hx)).deriv]
    exact hg x (interior_subset hx)

/-- The second-order constants (1/2) follow by integrating the elementary
log inequalities, via the monotone derivative theorem. -/
theorem entropyPiece_small {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) :
    (u-1)^2/2 ≤ entropyPiece u ∧ entropyPiece u ≤ (u-1)^2/(2*u) := by
  have mu : u ∈ Set.Icc u 1 := ⟨le_rfl,h1⟩
  have m1 : (1:ℝ) ∈ Set.Icc u 1 := ⟨h1,le_rfl⟩
  constructor
  · have mono : MonotoneOn (fun x : ℝ => (x-1)^2/2 - entropyPiece x) (Set.Icc u 1) := by
      apply monoOnInterval (g := fun x => x-1-Real.log x)
      · intro x hx
        have pos := hu.trans_le hx.1
        convert (polyDerivative 1 x).sub (entropyDeriv x pos) using 1
        · funext y; simp
        · simp
      · intro x hx
        exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hu.trans_le hx.1))
    have H := mono mu m1 h1
    simp [entropyPiece] at H ⊢
    linarith
  · have mono : MonotoneOn (fun x : ℝ => entropyPiece x - (x-1)^2/(2*u)) (Set.Icc u 1) := by
      apply monoOnInterval (g := fun x => Real.log x - (x-1)/u)
      · intro x hx
        exact (entropyDeriv x (hu.trans_le hx.1)).sub (polyDerivative u x)
      · intro x hx
        have xp := hu.trans_le hx.1
        have L := Real.one_sub_inv_le_log_of_pos xp
        have I : (x-1)/u ≤ 1-x⁻¹ := by
          rw [show 1-x⁻¹=(x-1)/x by field_simp]
          rw [div_le_div_iff₀ hu xp]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hx.1)]
        linarith
    have H := mono mu m1 h1
    simp [entropyPiece] at H ⊢
    linarith

theorem entropyPiece_large {u : ℝ} (h1 : 1 ≤ u) :
    0 ≤ entropyPiece u ∧ entropyPiece u ≤ (u-1)^2/2 := by
  have m1 : (1:ℝ) ∈ Set.Icc 1 u := ⟨le_rfl,h1⟩
  have mu : u ∈ Set.Icc 1 u := ⟨h1,le_rfl⟩
  constructor
  · have mono : MonotoneOn entropyPiece (Set.Icc 1 u) := by
      apply monoOnInterval (g := Real.log)
      · intro x hx
        exact entropyDeriv x (zero_lt_one.trans_le hx.1)
      · intro x hx
        exact Real.log_nonneg hx.1
    have H := mono m1 mu h1
    simpa [entropyPiece] using H
  · have mono : MonotoneOn (fun x : ℝ => (x-1)^2/2-entropyPiece x) (Set.Icc 1 u) := by
      apply monoOnInterval (g := fun x => x-1-Real.log x)
      · intro x hx
        convert (polyDerivative 1 x).sub (entropyDeriv x (zero_lt_one.trans_le hx.1)) using 1
        · funext y; simp
        · simp
      · intro x hx
        exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx.1))
    have H := mono m1 mu h1
    simp [entropyPiece] at H ⊢
    linarith

/-- Exact binomial rate bounds on the entire positive-tolerance lower-tail
domain. No local Taylor remainder assumptions. -/
theorem rate_quadratic_bounds {n r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (hm : (t:ℝ) ≤ mean n r) :
    let s := excess n r t
    s^2 / (2*mean n r) ≤ rate n r t ∧
    rate n r t ≤ s^2/(2*(t:ℝ)) + s^2/(2*((n:ℝ)-mean n r)) := by
  let m := mean n r
  let s := m-(t:ℝ)
  have tp : (0:ℝ)<t := Nat.cast_pos.mpr ht
  have mp : 0<m := tp.trans_le hm
  have rp : (0:ℝ)<r := by positivity
  have r2 : (2:ℝ)≤r := by exact_mod_cast hr
  have nm : (n:ℝ) = m*r := by dsimp [m,mean]; field_simp
  have vpos : 0 < (n:ℝ)-m := by rw [nm]; nlinarith [mul_pos mp (show 0 < (r:ℝ)-1 by linarith)]
  have tu : (t:ℝ)/m ≤ 1 := (div_le_one mp).mpr hm
  have vo : 1 ≤ ((n:ℝ)-t)/((n:ℝ)-m) := (le_div_iff₀ vpos).mpr (by linarith [hm])
  obtain ⟨l1,u1⟩ := entropyPiece_small (div_pos tp mp) tu
  obtain ⟨l2,u2⟩ := entropyPiece_large vo
  have eq : rate n r t = m*entropyPiece ((t:ℝ)/m) +
      ((n:ℝ)-m)*entropyPiece (((n:ℝ)-t)/((n:ℝ)-m)) := by
    unfold rate entropyPiece
    change (t:ℝ)*Real.log ((t:ℝ)/m)+((n:ℝ)-t)*Real.log (((n:ℝ)-t)/((n:ℝ)-m)) = _
    field_simp [mp.ne',vpos.ne']
    <;> ring
  have e1 : m*(((t:ℝ)/m-1)^2/2) = s^2/(2*m) := by dsimp [s]; field_simp <;> ring
  have e2 : m*(((t:ℝ)/m-1)^2/(2*((t:ℝ)/m))) = s^2/(2*(t:ℝ)) := by dsimp [s]; field_simp <;> ring
  have e3 : ((n:ℝ)-m)*((((n:ℝ)-t)/((n:ℝ)-m)-1)^2/2) =
      s^2/(2*((n:ℝ)-m)) := by dsimp [s]; field_simp <;> ring
  change s^2/(2*m) ≤ rate n r t ∧ rate n r t ≤ s^2/(2*(t:ℝ))+s^2/(2*((n:ℝ)-m))
  rw [eq,←e1,←e2,←e3]
  exact ⟨le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left l1 mp.le) (mul_nonneg vpos.le l2),
    add_le_add (mul_le_mul_of_nonneg_left u1 mp.le) (mul_le_mul_of_nonneg_left u2 vpos.le)⟩

end Vale.Companion
