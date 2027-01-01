import RoundedMomentBounds
import Mathlib.Analysis.Complex.Exponential
namespace Vale.CompanionSmall
open Finset
noncomputable section

theorem half_geometric_sum_le_two (m:ℕ) :
    ∑ i∈range m,(1/2:ℝ)^i ≤ 2 := by
  have eq : ∑ i∈range m,(1/2:ℝ)^i = 2*(1-(1/2:ℝ)^m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [eq]
  linarith [pow_nonneg (by norm_num:(0:ℝ)≤1/2) m]

/-- Normalized per-level coarse budget; dyadic levels of base 16. -/
theorem coarse_level_budget (d l:ℕ) (hd:1≤d) :
    Real.log 4*((8:ℝ)^l+2)/(16:ℝ)^(d*l) ≤
      3*Real.log 4*(1/2:ℝ)^l := by
  have h1 : (1:ℝ)≤(8:ℝ)^l := one_le_pow₀ (by norm_num)
  have h2 : (16:ℝ)^l≤(16:ℝ)^(d*l) := pow_le_pow_right₀ (by norm_num)
    (by have := Nat.mul_le_mul_right l hd; simpa using this)
  have hlog : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ Real.log 4*(3*(8:ℝ)^l)/(16:ℝ)^(d*l) := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left _ hlog) (by positivity)
      linarith
    _ ≤ Real.log 4*(3*(8:ℝ)^l)/(16:ℝ)^l :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = _ := by
      rw [show (1/2:ℝ)^l = (8/16:ℝ)^l by norm_num,div_pow]
      ring

/-- Polynomial domination of the fine-level exponential tail. -/
theorem exp_tail_power_bound (l p:ℕ) :
    Real.exp (-((4:ℝ)^l/8)) ≤ ((p.factorial:ℕ):ℝ)*8^p / (4:ℝ)^(l*p) := by
  have h := Real.pow_div_factorial_le_exp (x:=((4:ℝ)^l/8)) (by positivity) p
  rw [Real.exp_neg]
  have hp : 0<((4:ℝ)^l/8)^p/(p.factorial:ℝ) := by
    exact div_pos (by positivity) (by exact_mod_cast Nat.factorial_pos p)
  have H := one_div_le_one_div_of_le hp h
  rw [one_div] at H
  refine H.trans_eq ?_
  rw [one_div,inv_div,div_pow,pow_mul]
  field_simp

/-- Normalized fine-level budget. Constants depend only on d. The factor
16^(d*l) represents the net count increase beyond the central level. -/
theorem fine_level_budget (d:ℕ) :
    ∃ C:ℝ,0<C ∧ ∀ l:ℕ, 1≤l →
      (16:ℝ)^(d*l)*
      (2/(16:ℝ)^((d+1)*l) +
        ((((d+1)*l:ℕ):ℝ)*Real.log 16+2*Real.log 4)*
        (8*Real.exp (-((4:ℝ)^l/8)))) ≤ C*(1/2:ℝ)^l := by
  let p := 2*(d+1)
  let K : ℝ := (p.factorial:ℝ)*8^p
  have hK : 0<K := mul_pos (by exact_mod_cast Nat.factorial_pos p) (by positivity)
  let A : ℝ := ((d:ℝ)+1)*Real.log 16+2*Real.log 4
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨2+8*K*A,by positivity,?_⟩
  intro l hl
  have hbase : (4:ℝ)^(l*p) = (16:ℝ)^((d+1)*l) := by
    dsimp [p]
    rw [show l*(2*(d+1))=2*((d+1)*l) by ring,pow_mul]
    norm_num
  have hexp := exp_tail_power_bound l p
  rw [hbase] at hexp
  change Real.exp (-((4:ℝ)^l/8))≤K/(16:ℝ)^((d+1)*l) at hexp
  have hcoef : ((((d+1)*l:ℕ):ℝ)*Real.log 16+2*Real.log 4)≤A*((l:ℝ)+1) := by
    push_cast
    dsimp [A]
    have h16 := Real.log_nonneg (by norm_num : (1:ℝ)≤16)
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    nlinarith [mul_nonneg (show (0:ℝ)≤d by positivity) h16,
      mul_nonneg (show (0:ℝ)≤l by positivity) h4]
  have hcoef0 : 0≤((((d+1)*l:ℕ):ℝ)*Real.log 16+2*Real.log 4) := by positivity
  have hlpow_all (m:ℕ) : (m:ℝ)+1≤(2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ l ih =>
      rw [pow_succ]
      push_cast
      nlinarith [show (1:ℝ)≤(2:ℝ)^l from one_le_pow₀ (by norm_num)]
  have hlpow := hlpow_all l
  have hden : (16:ℝ)^((d+1)*l)=(16:ℝ)^(d*l)*(16:ℝ)^l := by
    rw [Nat.add_mul,pow_add,one_mul]
  have hratio : (16:ℝ)^(d*l)/(16:ℝ)^((d+1)*l)=(1/16:ℝ)^l := by
    rw [hden,div_pow]
    field_simp
    simp
  have hterm :
      ((((d+1)*l:ℕ):ℝ)*Real.log 16+2*Real.log 4)*
        (8*Real.exp (-((4:ℝ)^l/8))) ≤
      A*((l:ℝ)+1)*(8*(K/(16:ℝ)^((d+1)*l))) :=
    mul_le_mul hcoef (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity) (by positivity)
  calc
    _ ≤ (16:ℝ)^(d*l)*(2/(16:ℝ)^((d+1)*l) +
        A*((l:ℝ)+1)*(8*(K/(16:ℝ)^((d+1)*l)))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hterm _) (by positivity)
    _ = (1/16:ℝ)^l*(2+8*K*A*((l:ℝ)+1)) := by
      rw [←hratio]
      ring
    _ ≤ (1/16:ℝ)^l*((2+8*K*A)*(2:ℝ)^l) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := mul_le_mul_of_nonneg_left hlpow (show 0≤8*K*A by positivity)
      nlinarith [show (1:ℝ)≤(2:ℝ)^l from one_le_pow₀ (by norm_num)]
    _ = (2+8*K*A)*(1/8:ℝ)^l := by
      rw [show (1/8:ℝ)=(1/16:ℝ)*2 by norm_num,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity)

end
end Vale.CompanionSmall
