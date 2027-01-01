import RandomPairMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace Vale.CompanionSmall
open Finset
noncomputable section

theorem avg_mono_code {n:ℕ} {f g:(Fin n→Bool)→ℝ}
    (h:∀ w,f w≤g w) : fairAvg f ≤ fairAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _=>h w)) (by positivity)

theorem avg_add_code {n:ℕ} (f g:(Fin n→Bool)→ℝ) :
    fairAvg (fun w=>f w+g w)=fairAvg f+fairAvg g := by
  simp only [fairAvg,sum_add_distrib,add_div]

theorem avg_mul_code {n:ℕ} (a:ℝ) (f:(Fin n→Bool)→ℝ) :
    fairAvg (fun w=>a*f w)=a*fairAvg f := by
  simp only [fairAvg, ←mul_sum,mul_div_assoc]

/-- Actual fair-sign sub-Gaussian MGF for arbitrary real coefficients.
The right side carries the exact squared Euclidean norm. -/
theorem fair_sign_mgf_bound {n:ℕ} (a:Fin n→ℝ) (lam:ℝ) :
    fairAvg (fun w=>Real.exp (lam*signedSum a w)) ≤
      Real.exp (lam^2*(∑ i,(a i)^2)/2) := by
  classical
  let f (i:Fin n) (b:Bool) : ℝ := Real.exp (lam*a i*(if b then 1 else -1))
  have ef (w:Fin n→Bool) :
      Real.exp (lam*signedSum a w)=∏ i, f i (w i) := by
    rw [signedSum,mul_sum,Real.exp_sum]
    apply prod_congr rfl
    intro i _
    dsimp [f]
    ring_nf
  have es : (∑ w:Fin n→Bool,Real.exp (lam*signedSum a w)) =
      ∏ i, (2*Real.cosh (lam*a i)) := by
    simp_rw [ef]
    rw [←Fintype.prod_sum f]
    apply prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    dsimp [f]
    rw [mul_one,mul_neg, mul_one,Real.cosh_eq]
    ring
  unfold fairAvg
  rw [es,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^n≠0)]
  calc
    _ ≤ ∏ i, Real.exp ((lam*a i)^2/2) :=
      prod_le_prod₀ (fun i _=>by rw [Real.cosh_eq]; positivity) (fun i _=>Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [←Real.exp_sum]
      congr 1
      simp_rw [mul_pow]
      simp_rw [div_eq_mul_inv]
      rw [←sum_mul,←mul_sum]
      
/-- Bound the absolute-value exponential moment by the two symmetric
linear-form moments. -/
theorem fair_sign_abs_mgf_bound {n:ℕ} (a:Fin n→ℝ) (lam:ℝ) (hlam:0≤lam) :
    fairAvg (fun w=>Real.exp (lam*|signedSum a w|)) ≤
      2*Real.exp (lam^2*(∑ i,(a i)^2)/2) := by
  have point (w:Fin n→Bool) : Real.exp (lam*|signedSum a w|) ≤
      Real.exp (lam*signedSum a w)+Real.exp ((-lam)*signedSum a w) := by
    rcases le_total 0 (signedSum a w) with h|h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos ((-lam)*signedSum a w)]
    · rw [abs_of_nonpos h, mul_neg,←neg_mul]
      linarith [Real.exp_pos (lam*signedSum a w)]
  have H := avg_mono_code point
  rw [avg_add_code] at H
  have H1 := fair_sign_mgf_bound a lam
  have H2 := fair_sign_mgf_bound a (-lam)
  rw [neg_sq] at H2
  linarith

/-- Rounded symbol uses the same nearest-multiple convention as the
paper; ties use floor(x+1/2), without affecting the finite bound. -/
def nearestSymbol (Δ x:ℝ) : ℤ := ⌊x/Δ+1/2⌋

theorem nearest_symbol_error (Δ x:ℝ) (hΔ:0<Δ) :
    |x-(nearestSymbol Δ x:ℝ)*Δ| ≤ Δ/2 := by
  have h1 := Int.floor_le (x/Δ+1/2)
  have h2 := Int.lt_floor_add_one (x/Δ+1/2)
  change (nearestSymbol Δ x:ℝ)≤x/Δ+1/2 at h1
  change x/Δ+1/2<(nearestSymbol Δ x:ℝ)+1 at h2
  have h1' := mul_le_mul_of_nonneg_right h1 hΔ.le
  have h2' := mul_lt_mul_of_pos_right h2 hΔ
  have he : x/Δ*Δ=x := div_mul_cancel₀ _ hΔ.ne'
  rw [add_mul,he] at h1' h2'
  rw [abs_le]
  constructor <;> linarith
  
theorem nearest_symbol_collision {Δ x y:ℝ} (hΔ:0<Δ)
    (h : nearestSymbol Δ x=nearestSymbol Δ y) : |x-y|≤Δ := by
  have H := abs_sub_le x ((nearestSymbol Δ x:ℝ)*Δ) y
  rw [abs_sub_comm ((nearestSymbol Δ x:ℝ)*Δ) y] at H
  have hx := nearest_symbol_error Δ x hΔ
  have hy := nearest_symbol_error Δ y hΔ
  rw [←h] at hy
  linarith

/-- Absolute rounded symbol size is bounded by |x|/Δ+1. -/
theorem nearest_symbol_abs (Δ x:ℝ) (hΔ:0<Δ) :
    |(nearestSymbol Δ x:ℝ)|≤ |x|/Δ+1 := by
  have h := abs_sub_le ((nearestSymbol Δ x:ℝ)*Δ) x 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hΔ,abs_sub_comm ((nearestSymbol Δ x:ℝ)*Δ) x] at h
  have he := nearest_symbol_error Δ x hΔ
  have H : |(nearestSymbol Δ x:ℝ)| ≤ (|x|+Δ/2)/Δ := (le_div_iff₀ hΔ).mpr (by linarith)
  calc
    _ ≤ (|x|+Δ/2)/Δ := H
    _ = |x|/Δ+1/2 := by field_simp
    _ ≤ _ := by linarith

end
end Vale.CompanionSmall
