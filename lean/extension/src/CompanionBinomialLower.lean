import CompanionTiltCost
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Exact point-mass lower estimates and tilted short-interval sums. -/
namespace Vale.CompanionLarge
open Finset
open scoped BigOperators

theorem binMass_pos {N z : ℕ} (hz : z ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < binMass N z p := by
  have nc : 0 < (N.choose z:ℝ) := by exact_mod_cast Nat.choose_pos hz
  unfold binMass
  positivity

private theorem log_choose {N z : ℕ} (hz : z ≤ N) :
    Real.log (N.choose z : ℝ) =
      Real.log (N.factorial:ℝ)-Real.log (z.factorial:ℝ)-Real.log ((N-z).factorial:ℝ) := by
  have cp : 0 < (N.choose z:ℝ) := by exact_mod_cast Nat.choose_pos hz
  have eq : (N.choose z:ℝ)*(z.factorial:ℝ)*((N-z).factorial:ℝ) = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hz
  have H := congrArg Real.log eq
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul cp.ne' (by positivity)] at H
  linarith

/-- Stirling's global estimates imply a point probability at its
own integer mean bounded below by c / sqrt(z). No restriction on
N/z is needed, and no asymptotic theorem is invoked. -/
theorem bin_mass_mean_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 0 < z → z < N →
        c/Real.sqrt (z:ℝ) ≤ binMass N z ((z:ℝ)/N) := by
  let b := 1-(12:ℝ)⁻¹-Real.log 2/2
  let U := Real.log (Stirling.stirlingSeq 1)
  let c := Real.exp (b-2*U-Real.log 2/2)
  refine ⟨c, Real.exp_pos _, ?_⟩
  intro N z zp zN
  have Nz : 0 < (N:ℝ) := by exact_mod_cast (zp.trans zN)
  have zz : 0 < (z:ℝ) := by exact_mod_cast zp
  have sz : 0 < N-z := Nat.sub_pos_of_lt zN
  have vpos : 0 < ((N-z:ℕ):ℝ) := Nat.cast_pos.mpr sz
  let q := (z:ℝ)/N
  have qp : 0 < q := div_pos zz Nz
  have q1 : q < 1 := (div_lt_iff₀ Nz).mpr (by simpa using (show (z:ℝ)<N by exact_mod_cast zN))
  have eq1 : 1-q = ((N-z:ℕ):ℝ)/N := by
    dsimp [q]
    rw [Nat.cast_sub zN.le]
    field_simp
  have base : Real.log (binMass N z q) =
      Real.log (N.factorial:ℝ)-Real.log (z.factorial:ℝ)-Real.log ((N-z).factorial:ℝ) +
         (z:ℝ)*(Real.log z-Real.log N) +
         ((N-z:ℕ):ℝ)*(Real.log ((N-z:ℕ):ℝ)-Real.log N) := by
    rw [log_binMass zN.le qp q1,log_choose zN.le,eq1,Real.log_div vpos.ne' Nz.ne']
    dsimp [q]
    rw [Real.log_div zz.ne' Nz.ne']
  have expr : Real.log (binMass N z q) =
      Real.log (Stirling.stirlingSeq N) - Real.log (Stirling.stirlingSeq z) -
      Real.log (Stirling.stirlingSeq (N-z)) +
      (Real.log (2*(N:ℝ))-Real.log (2*(z:ℝ))-Real.log (2*((N-z:ℕ):ℝ)))/2 := by
    rw [base,Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula,
      Stirling.log_stirlingSeq_formula]
    rw [Real.log_div Nz.ne' (Real.exp_ne_zero 1),
      Real.log_div zz.ne' (Real.exp_ne_zero 1),
      Real.log_div vpos.ne' (Real.exp_ne_zero 1),Real.log_exp]
    push_cast [Nat.cast_sub zN.le]
    ring
  have lower (n : ℕ) (h : 0 < n) : b ≤ Real.log (Stirling.stirlingSeq n) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact Stirling.log_stirlingSeq_bounded_by_constant k
  have upper (n : ℕ) (h : 0 < n) : Real.log (Stirling.stirlingSeq n) ≤ U := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact Stirling.log_stirlingSeq'_antitone (show (0:ℕ) ≤ k by omega)
  have logcmp : Real.log (2*((N-z:ℕ):ℝ)) ≤ Real.log (2*(N:ℝ)) := by
    apply Real.log_le_log (by positivity)
    gcongr
    exact_mod_cast Nat.sub_le N z
  have lz : Real.log (2*(z:ℝ)) = Real.log 2 + Real.log z :=
    Real.log_mul (by norm_num) zz.ne'
  change c/Real.sqrt (z:ℝ) ≤ binMass N z q
  apply (Real.log_le_log_iff (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 zz))
    (binMass_pos zN.le qp q1)).mp
  rw [Real.log_div (Real.exp_ne_zero _) (Real.sqrt_pos.2 zz).ne',Real.log_exp,
      Real.log_sqrt zz.le, expr, lz]
  linarith [lower N (zp.trans zN),upper z zp,upper (N-z) sz,logcmp]

/-- General binomial point probability lower bound obtained by exact
tilting to its integer mean. -/
theorem bin_mass_point_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 0 < z → z < N →
      ∀ p : ℝ, 0 < p → p < 1 →
        c/Real.sqrt (z:ℝ) * Real.exp (-(N:ℝ)*bernoulliKL ((z:ℝ)/N) p) ≤
        binMass N z p := by
  obtain ⟨c,cp,H⟩ := bin_mass_mean_lower
  refine ⟨c,cp,?_⟩
  intro N z zp zN p pp p1
  have Nz : 0 < (N:ℝ) := by exact_mod_cast (zp.trans zN)
  let q := (z:ℝ)/N
  have qp : 0 < q := div_pos (by exact_mod_cast zp) Nz
  have q1 : q < 1 := (div_lt_iff₀ Nz).mpr (by simpa using (show (z:ℝ)<N by exact_mod_cast zN))
  have T := binomial_tilt_log (k:=z) (z:=z) zp zN zN.le pp p1
  dsimp only at T
  simp only [sub_self,zero_mul,sub_zero] at T
  change Real.log (binMass N z p) - Real.log (binMass N z q) = -(N:ℝ)*bernoulliKL q p at T
  rw [sub_eq_iff_eq_add] at T
  have heq : binMass N z p = binMass N z q * Real.exp (-(N:ℝ)*bernoulliKL q p) := by
    rw [← Real.exp_log (binMass_pos zN.le pp p1),T,Real.exp_add,
        Real.exp_log (binMass_pos zN.le qp q1),mul_comm]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (H N z zp zN) (Real.exp_pos _).le
end Vale.CompanionLarge
