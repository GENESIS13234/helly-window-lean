import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace Vale.CompanionSmall
noncomputable section

/-- Uniform rounding and asymptotic comparison used in the deterministic
existence upper side.  This has no probability or geometry hypothesis. -/
theorem round_excess (A D : ℝ) (hA0 : 0≤A) (hA1 : A≤1/2) (hD:0<D) :
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, ∀ t≥t₀, ∃ m : ℕ,
      0<m ∧ (t:ℝ)+D*Real.rpow (m:ℝ) A < m ∧
        (m:ℝ)-t ≤ C*Real.rpow (t:ℝ) A := by
  let B : ℝ := 2*D+1
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B+1,by positivity,⌈(B+1)^2⌉₊+1,?_⟩
  intro t ht
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have htpos : (0:ℝ)<t := lt_of_lt_of_le zero_lt_one ht1
  have htB : (B+1)^2 ≤ (t:ℝ) := by
    have h := Nat.le_ceil ((B+1)^2)
    have h' : (⌈(B+1)^2⌉₊:ℝ)≤t := by exact_mod_cast (show ⌈(B+1)^2⌉₊≤t by omega)
    exact h.trans h'
  let u := Real.rpow (t:ℝ) A
  have hu1 : 1≤u := Real.one_le_rpow ht1 hA0
  have huS : u≤Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA1
  have hBS : B+1≤Real.sqrt (t:ℝ) := by
    have hh := Real.sqrt_le_sqrt htB
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0≤B+1)] at hh
    exact hh
  have hS1 : 1≤Real.sqrt (t:ℝ) := by
    simpa using Real.sqrt_le_sqrt ht1
  have huB : B*u+1≤(t:ℝ) := by
    calc
      _ ≤ (B+1)*Real.sqrt (t:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left huS hB.le]
      _ ≤ (Real.sqrt (t:ℝ))*Real.sqrt t :=
        mul_le_mul_of_nonneg_right hBS (Real.sqrt_nonneg _)
      _ = t := Real.mul_self_sqrt htpos.le
  let m : ℕ := t+⌈B*u⌉₊
  have mpos : 0<m := by dsimp [m]; omega
  have mlow : (t:ℝ)+B*u ≤ m := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil (B*u)]
  have mhigh : (m:ℝ) ≤ (t:ℝ)+B*u+1 := by
    dsimp [m]
    push_cast
    have hu0:0≤u := by linarith
    linarith [Nat.ceil_lt_add_one (show 0≤B*u by positivity)]
  have m2 : (m:ℝ)≤2*t := by linarith
  have hp : Real.rpow (m:ℝ) A ≤ 2*u := by
    calc
      _ ≤ Real.rpow (2*(t:ℝ)) A := Real.rpow_le_rpow (by positivity) m2 hA0
      _ = Real.rpow 2 A*u := by exact Real.mul_rpow (by norm_num : (0:ℝ)≤2) htpos.le
      _ ≤ 2*u := by
        have h : Real.rpow (2:ℝ) A ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
            (show A≤1 by linarith)
        exact mul_le_mul_of_nonneg_right h (by linarith)
  refine ⟨m,mpos,?_,?_⟩
  · have hb := mul_le_mul_of_nonneg_left hp hD.le
    dsimp [B] at mlow
    linarith
  · change (m:ℝ)-t≤(B+1)*u
    linarith

end
end Vale.CompanionSmall
