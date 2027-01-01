import CompanionLarge

namespace Vale.CompanionLarge
/-- The precise crossover in the upper bound. A rate-polynomial additive
failure bound and rate-polynomial block cost in the overlapping regime
give a single bound of order min(R,R^h). This theorem is a deterministic
implication, not a proof of either required statistical bound. -/
theorem upper_log_min_separate {h : ℕ} (hh : 0 < h) {R A Ktail Kblock p : ℝ}
    (hR : 0 < R) (hA : 1 ≤ A) (hKt : 0 ≤ Ktail) (hKb : 0 ≤ Kblock)
    (small : Ktail*((1/A)^h) ≤ 1/2) (tail : 1-p ≤ Ktail*R^h)
    (block : 1/A ≤ R → 0 < p ∧ -Real.log p ≤ Kblock*R) :
    0 < p ∧ -Real.log p ≤ max (2*Ktail) (Kblock*A^(h-1)) * min R (R^h) := by
  have Apos : 0 < A := zero_lt_one.trans_le hA
  have Ainv : 0 < 1/A := one_div_pos.mpr Apos
  have Ainv1 : 1/A ≤ 1 := (div_le_iff₀ Apos).mpr (by linarith)
  have mx : 0 ≤ max (2*Ktail) (Kblock*A^(h-1)) := by positivity
  by_cases b : 1/A ≤ R
  · obtain ⟨pp,bound⟩ := block b
    have AR : 1 ≤ A*R := by
      have := (div_le_iff₀ Apos).mp b
      linarith
    have powAR : 1 ≤ (A*R)^(h-1) := one_le_pow₀ AR
    have powA : 1 ≤ A^(h-1) := one_le_pow₀ hA
    have Rle : R ≤ A^(h-1)*R^h := by
      calc
        R = R*1 := by ring
        _ ≤ R*(A*R)^(h-1) := mul_le_mul_of_nonneg_left powAR hR.le
        _ = _ := by
          have hp : R^h = R^(h-1)*R := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hh)]
          rw [hp,mul_pow]
          ring
    refine ⟨pp,bound.trans ?_⟩
    rw [mul_min_of_nonneg _ _ mx]
    apply le_min
    · calc
        Kblock*R ≤ (Kblock*A^(h-1))*R := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hKb powA) hR.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
    · calc
        Kblock*R ≤ Kblock*(A^(h-1)*R^h) := mul_le_mul_of_nonneg_left Rle hKb
        _ = (Kblock*A^(h-1))*R^h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR.le _)
  · have Rsmall : R ≤ 1/A := le_of_not_ge b
    have R1 : R ≤ 1 := Rsmall.trans Ainv1
    have Kpow : Ktail*R^h ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le Rsmall _) hKt).trans small
    obtain ⟨pp,bound⟩ := Vale.WindowLog.small_failure (mul_nonneg hKt (pow_nonneg hR.le _)) tail Kpow
    refine ⟨pp,bound.trans ?_⟩
    have nmin : min R (R^h) = R^h := min_eq_right
      (by simpa using pow_le_pow_of_le_one hR.le R1 (Nat.one_le_of_lt hh))
    rw [nmin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR.le _)


/-- Exact rounding of the intended block size x/A, with x=exp(J/h).
The block premise remains an actual success lower bound; no polynomial
tail coefficient has to dominate the block coefficient. -/
theorem floor_crossover {h r b : ℕ} (hh : 0 < h) (hr : 0 < r) (hb : 0 < b)
    {x A K L p : ℝ} (hx : 0 < x) (hA : 1 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (floor1 : (b:ℝ) ≤ x/A) (floor2 : x/A ≤ 2*(b:ℝ))
    (small : K*((1/A)^h) ≤ 1/2)
    (tail : 1-p ≤ K*((r:ℝ)/x)^h)
    (block : b ≤ r → 0 < p ∧ -Real.log p ≤ L*(r:ℝ)/b) :
    0 < p ∧ -Real.log p ≤
      max (2*K) ((2*L*A)*A^(h-1)) * min ((r:ℝ)/x) (((r:ℝ)/x)^h) := by
  have Apos : 0 < A := zero_lt_one.trans_le hA
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  apply upper_log_min_separate hh (div_pos rp hx) hA hK (by positivity) small tail
  intro threshold
  have h := (le_div_iff₀ hx).mp threshold
  have br : b ≤ r := by
    have H : x/A ≤ (r:ℝ) := by simpa [one_div,div_eq_mul_inv,mul_comm] using h
    exact_mod_cast floor1.trans H
  obtain ⟨pos,bd⟩ := block br
  refine ⟨pos,bd.trans ?_⟩
  have F := (div_le_iff₀ Apos).mp floor2
  have X : L*(r:ℝ)/b ≤ (2*L*A)*((r:ℝ)/x) := by
    apply (div_le_iff₀ bp).mpr
    rw [show (2*L*A)*((r:ℝ)/x)*(b:ℝ) =
      ((2*(b:ℝ))*A)*(L*(r:ℝ))/x by ring]
    apply (le_div_iff₀ hx).mpr
    nlinarith only [mul_le_mul_of_nonneg_right F (mul_nonneg hL rp.le)]
  exact X

end Vale.CompanionLarge
