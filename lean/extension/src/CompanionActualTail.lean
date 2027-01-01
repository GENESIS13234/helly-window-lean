import CompanionConditionalUpper
import CompanionHellyGrowth
import CompanionPilotUniform

/-! Integration of the exact original large-deviation targets. This file
is meaningful only after every imported proof, including the uniform
pilot tail, has been successfully rebuilt. -/
namespace Vale.CompanionLarge
open Vale.CompanionUpper Vale.CompanionPacking

theorem uniform_growing_from_oneColour (C : ℝ) (v : ℕ) (hC : 0≤C) (hv : 0<v) :
    UniformGrowingTail C v (max 1 (oneColourConst C v)) (16*v) := by
  intro n r t hn hr ht hJ u hu huJ N l hl F full grow low high c
  let J := Vale.Companion.rate n r t
  let Q := Vale.Companion.Q n r t
  let m := Vale.Companion.mean n r
  let lam := growingLambda n r t
  have Jm : J≤2*m := by
    have H := rate_upper_mean (Nat.cast_pos.mpr hn) (by exact_mod_cast hr) (Nat.cast_nonneg t) ht
    change (n:ℝ)*bernoulliKL ((t:ℝ)/n) (1/(r:ℝ))≤2*m at H
    rw [← rate_bernoulliKL hn hr] at H
    exact H
  have clip := natural_rate_clipping hn hr ht hJ
  have nonlam : 0≤lam := clip.1
  have size (a : ℝ) (ha : 2≤a) : eta a lam*Real.sqrt m≤8*Real.sqrt J :=
    (natural_clipped_size_bounds hn hr ha ht hJ).1
  have lambdaSize : lam*Real.sqrt m≤24*Real.sqrt J*Real.log (2+J) :=
    (natural_clipped_size_bounds hn hr (by exact_mod_cast hr : (2:ℝ)≤r) ht hJ).2.1
  have shift (a : ℝ) (ha : 2≤a) : (lam-eta a lam)*m≤192*J*Real.log (2+J) :=
    (natural_clipped_size_bounds hn hr ha ht hJ).2.2.2
  have H := oneColour_uniform hl F full C m J lam u v hv hC hJ Jm nonlam hu huJ
    low high size lambdaSize shift grow c
  have Qn : 0≤Q := by change 0≤2+J; linarith
  refine H.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg Qn _)) (Real.exp_pos _).le


end Vale.CompanionLarge
