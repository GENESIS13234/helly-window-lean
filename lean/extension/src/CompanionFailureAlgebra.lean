import CompanionGroup
namespace Vale.CompanionUpper
open Finset Vale.WindowUpper Vale.CompanionLarge
open scoped BigOperators

/-- Purely analytic absorption of a fixed coefficient into a power of
Q≥4. No asymptotic claims are needed. -/
theorem absorb_coefficient {A Q : ℝ} {k : ℕ} (A1 : 1≤A) (Q4 : 4≤Q) :
    A*Q^k ≤ Q^((k:ℝ)+2*Real.log A) := by
  have Ap : 0<A := zero_lt_one.trans_le A1
  have Qp : 0<Q := by linarith
  have Al : 0≤Real.log A := Real.log_nonneg A1
  have lQ : (1/2:ℝ)≤Real.log Q := by
    have H := Real.one_sub_inv_le_log_of_pos Qp
    have invB : Q⁻¹ ≤ (1/4:ℝ) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) Q4
    linarith
  have expB : A≤Q^(2*Real.log A) := by
    calc
      _ = Real.exp (Real.log A) := (Real.exp_log Ap).symm
      _ ≤ Real.exp (Real.log Q*(2*Real.log A)) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr lQ) Al])
      _ = _ := (Real.rpow_def_of_pos Qp (2*Real.log A)).symm
  calc
    _ ≤ Q^(2*Real.log A)*Q^k := mul_le_mul_of_nonneg_right expB (by positivity)
    _ = _ := by rw [← Real.rpow_natCast Q k,← Real.rpow_add Qp,add_comm]

/-- Convert the literal rounded-score union bound into a polynomial
times the paper's R^h. This exact algebraic step is independent of the
one-colour lemma and the geometry. -/
theorem rounded_bound_to_rate {h n r t v : ℕ} (hh : 0<h) (hr : 2≤r)
    (hJ : 2≤Vale.Companion.rate n r t) (A : ℝ) (A0 : 0≤A) :
    let J := Vale.Companion.rate n r t
    let Q := Vale.Companion.Q n r t
    ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h*(A*Q^v)^h*Real.exp (32+(h:ℝ)-J) ≤
      (A^h*Real.exp (32+(h:ℝ)))*Q^((1+v)*h)*(Vale.Companion.R h n r t)^h := by
  let J := Vale.Companion.rate n r t
  let Q := Vale.Companion.Q n r t
  have J0 : 0≤J := by dsimp [J]; linarith
  have Qp : 0<Q := by dsimp [Q,Vale.Companion.Q]; linarith
  have r1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have rp : 0<(r:ℝ) := by linarith
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr hh
  have floorJ : (⌊J⌋₊:ℝ)≤J := Nat.floor_le J0
  have count : ((1+r*(⌊J⌋₊+1):ℕ):ℝ)≤(r:ℝ)*Q := by
    push_cast
    change 1+(r:ℝ)*((⌊J⌋₊:ℝ)+1)≤(r:ℝ)*(2+J)
    nlinarith only [mul_le_mul_of_nonneg_left floorJ rp.le,r1]
  have Rpow : (Vale.Companion.R h n r t)^h=(r:ℝ)^h*Real.exp (-J) := by
    unfold Vale.Companion.R
    rw [mul_pow,← Real.exp_nat_mul]
    congr 1
    change Real.exp ((h:ℝ)*(-J/(h:ℝ)))=Real.exp (-J)
    congr 1
    field_simp
  change ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h*(A*Q^v)^h*Real.exp (32+(h:ℝ)-J) ≤
    (A^h*Real.exp (32+(h:ℝ)))*Q^((1+v)*h)*(Vale.Companion.R h n r t)^h
  calc
    _ ≤ ((r:ℝ)*Q)^h*(A*Q^v)^h*Real.exp (32+(h:ℝ)-J) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) count _) (by positivity)) (by positivity)
    _ = _ := by
      rw [Rpow,sub_eq_add_neg,Real.exp_add,add_mul,one_mul,pow_add,pow_mul]
      simp only [mul_pow]
      ring
end Vale.CompanionUpper
