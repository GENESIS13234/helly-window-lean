import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Vale.CompanionLarge
open Filter

/-- For each fixed h and polynomial exponent D, the integer block
floor eventually exceeds J⁴, and loses at most a factor two. -/
theorem rate_block_floor (h D : ℕ) (hh : 0 < h) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J →
      let Q := 2+J
      let x := Real.exp (J/(h:ℝ))/Q^D
      let b := ⌊x⌋₊
      2 ≤ b ∧ J^4 ≤ (b:ℝ) ∧ (b:ℝ) ≤ x ∧ x ≤ 2*(b:ℝ) := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have tend : Tendsto (fun J : ℝ => Real.exp (J/(h:ℝ))/J^(D+4)) atTop atTop := by
    have H := tendsto_exp_mul_div_rpow_atTop ((D+4:ℕ):ℝ) (1/(h:ℝ)) (one_div_pos.mpr hp)
    convert H using 1
    funext J
    rw [Real.rpow_natCast]
    ring
  obtain ⟨J₁,H⟩ := eventually_atTop.1 (tend.eventually (eventually_ge_atTop ((2:ℝ)^(D+1))))
  refine ⟨max 2 J₁,by linarith [le_max_left (2:ℝ) J₁],?_⟩
  intro J hJ
  let Q := 2+J
  let x := Real.exp (J/(h:ℝ))/Q^D
  let b := ⌊x⌋₊
  have J2 : 2 ≤ J := (le_max_left _ _).trans hJ
  have Jp : 0 < J := by linarith
  have Qp : 0 < Q := by dsimp [Q]; linarith
  have QJ : Q ≤ 2*J := by dsimp [Q]; linarith
  have powQ : Q^D ≤ (2*J)^D := pow_le_pow_left₀ Qp.le QJ _
  have low := H J ((le_max_right _ _).trans hJ)
  have expLow := (le_div_iff₀ (pow_pos Jp (D+4))).mp low
  have J4 : 1 ≤ J^4 := one_le_pow₀ (by linarith)
  have prod : 2*J^4*Q^D ≤ Real.exp (J/(h:ℝ)) := by
    calc
      _ ≤ 2*J^4*(2*J)^D := mul_le_mul_of_nonneg_left powQ (by positivity)
      _ = (2:ℝ)^(D+1)*J^(D+4) := by rw [mul_pow,pow_succ,pow_add]; ring
      _ ≤ _ := expLow
  have hx : 2*J^4 ≤ x := (le_div_iff₀ (pow_pos Qp D)).mpr prod
  have xp : 0 ≤ x := by positivity
  have bup : (b:ℝ) ≤ x := Nat.floor_le xp
  have blow : x < (b:ℝ)+1 := Nat.lt_floor_add_one x
  have bJ : J^4 ≤ (b:ℝ) := by linarith
  have b2 : 2 ≤ b := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) J2 4
    have hb : (2:ℝ) ≤ b := by norm_num at H; linarith
    exact_mod_cast hb
  have b2' : (2:ℝ) ≤ b := by exact_mod_cast b2
  exact ⟨b2,bJ,bup,by linarith⟩

end Vale.CompanionLarge
