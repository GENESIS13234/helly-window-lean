import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Signed-distance energy, exact one-dimensional projected identity.

This is the first half of a possible Fourier-free proof of the companion
grid/random-cell energy estimates. It is not in itself the manuscript's
d-dimensional Energy lemma.
-/
namespace Vale.CompanionSmall
open Finset Set MeasureTheory
noncomputable section

/-- Weighted pair-square identity, before any analytic step. -/
theorem weighted_pair_square_zero_sum {I : Type*} [Fintype I]
    (w y : I → ℝ) (hzero : ∑ i, w i = 0) :
    -(∑ i, ∑ j, w i*w j*(y i-y j)^2) = 2*(∑ i, w i*y i)^2 := by
  classical
  have row (i : I) :
      (∑ j, w i*w j*(y i-y j)^2) =
       (w i*(y i)^2)*(∑ j, w j) -
       (2*w i*y i)*(∑ j, w j*y j) +
       w i*(∑ j, w j*(y j)^2) := by
    calc
      _ = ∑ j, ((w i*(y i)^2)*w j - (2*w i*y i)*(w j*y j) +
          w i*(w j*(y j)^2)) := by
          apply sum_congr rfl
          intro j _
          ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,mul_sum]
  simp_rw [row, hzero, mul_zero, zero_sub]
  rw [sum_add_distrib, sum_neg_distrib, ← sum_mul]
  have h1 : (∑ i, 2*w i*y i) = 2*(∑ i,w i*y i) := by
    simp only [mul_assoc, ← mul_sum]
  rw [h1, ← sum_mul, hzero, zero_mul, add_zero]
  ring

/-- Scalar threshold indicator, inclusive on the right side. -/
noncomputable def thresholdStep (u t : ℝ) : ℝ := if u ≤ t then 1 else 0

private theorem threshold_separation_le (u v : ℝ) (h : u ≤ v) :
    (fun t => (thresholdStep u t-thresholdStep v t)^2) =
      (Ico u v).indicator (fun _ => (1:ℝ)) := by
  funext t
  by_cases hu : u ≤ t
  · by_cases hv : v ≤ t
    · simp [thresholdStep, hu,hv,not_lt_of_ge hv]
    · simp [thresholdStep, hu,hv,lt_of_not_ge hv]
  · have hv : ¬ v ≤ t := fun hvt => hu (h.trans hvt)
    simp [thresholdStep, hu,hv]

/-- The square of the difference of two step functions is integrable. -/
theorem threshold_separation_integrable (u v : ℝ) :
    Integrable (fun t => (thresholdStep u t-thresholdStep v t)^2) volume := by
  rcases le_total u v with huv | hvu
  · rw [threshold_separation_le u v huv]
    exact (integrableOn_const (C:=(1:ℝ)) (by rw [Real.volume_Ico]; finiteness)).integrable_indicator measurableSet_Ico
  · rw [show (fun t => (thresholdStep u t-thresholdStep v t)^2) =
      (fun t => (thresholdStep v t-thresholdStep u t)^2) by funext t; ring,
      threshold_separation_le v u hvu]
    exact (integrableOn_const (C:=(1:ℝ)) (by rw [Real.volume_Ico]; finiteness)).integrable_indicator measurableSet_Ico

/-- Exact full-line integral: the threshold mismatch length is the
distance of the two projected atoms. -/
theorem threshold_separation_integral (u v : ℝ) :
    (∫ t : ℝ, (thresholdStep u t-thresholdStep v t)^2) = |u-v| := by
  rcases le_total u v with huv | hvu
  · rw [threshold_separation_le u v huv, integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico_of_le huv, smul_eq_mul, mul_one, abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  · rw [show (fun t => (thresholdStep u t-thresholdStep v t)^2) =
      (fun t => (thresholdStep v t-thresholdStep u t)^2) by funext t; ring,
      threshold_separation_le v u hvu, integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico_of_le hvu, smul_eq_mul, mul_one, abs_of_nonneg (sub_nonneg.mpr hvu)]

/-- Cumulative mass of a finite signed measure along a real projection.
Repeated projected locations remain separate atoms and cause no issue. -/
noncomputable def projectedCumulative {I : Type*} [Fintype I]
    (w x : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i*thresholdStep (x i) t

/-- Negative signed-distance quadratic form of a finite real projection. -/
noncomputable def projectedEnergy {I : Type*} [Fintype I]
    (w x : I → ℝ) : ℝ := -(∑ i, ∑ j, w i*w j*|x i-x j|)

private theorem projected_integrable_kernel {I : Type*} [Fintype I]
    (w x : I → ℝ) :
    Integrable (fun t : ℝ => -(∑ i, ∑ j,
      w i*w j*(thresholdStep (x i) t-thresholdStep (x j) t)^2)) volume := by
  apply Integrable.neg
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (threshold_separation_integrable (x i) (x j)).const_mul _

/-- The square of the projected cumulative mass is integrable for every
zero-total finite signed measure. -/
theorem projected_cumulative_square_integrable {I : Type*} [Fintype I]
    (w x : I → ℝ) (hzero : ∑ i, w i = 0) :
    Integrable (fun t => (projectedCumulative w x t)^2) volume := by
  have h := (projected_integrable_kernel w x).const_mul (1/2)
  convert h using 1
  funext t
  rw [weighted_pair_square_zero_sum w (fun i => thresholdStep (x i) t) hzero]
  unfold projectedCumulative
  ring

/-- Exact real projection energy identity. All sums are finite, the
integral is over Lebesgue measure on ℝ, and integrability is proved. -/
theorem projected_energy_identity {I : Type*} [Fintype I]
    (w x : I → ℝ) (hzero : ∑ i, w i = 0) :
    projectedEnergy w x = 2 * ∫ t : ℝ, (projectedCumulative w x t)^2 := by
  have hkernel : (fun t : ℝ => -(∑ i, ∑ j,
      w i*w j*(thresholdStep (x i) t-thresholdStep (x j) t)^2)) =
      (fun t => 2*(projectedCumulative w x t)^2) := by
    funext t
    exact weighted_pair_square_zero_sum w (fun i => thresholdStep (x i) t) hzero
  have hrow (i : I) : Integrable (fun t : ℝ => ∑ j,
      w i*w j*(thresholdStep (x i) t-thresholdStep (x j) t)^2) volume := by
    apply integrable_finsetSum
    intro j _
    exact (threshold_separation_integrable (x i) (x j)).const_mul _
  calc
    projectedEnergy w x = ∫ t : ℝ, -(∑ i, ∑ j,
        w i*w j*(thresholdStep (x i) t-thresholdStep (x j) t)^2) := by
      unfold projectedEnergy
      rw [integral_neg, integral_finsetSum univ (fun i _ => hrow i)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum univ (fun j _ =>
        (threshold_separation_integrable (x i) (x j)).const_mul (w i*w j))]
      apply sum_congr rfl
      intro j _
      rw [integral_const_mul, threshold_separation_integral]
    _ = _ := by rw [hkernel, integral_const_mul]

/-- Projection bound: a zero-total signed measure in a real interval
with all threshold cumulative masses bounded by L has signed-distance
energy at most 2 times interval length times L². -/
theorem projected_energy_bound {I : Type*} [Fintype I]
    (w x : I → ℝ) (hzero : ∑ i, w i = 0)
    (lo hi L : ℝ) (hlohi : lo ≤ hi) (hL : 0 ≤ L)
    (hlo : ∀ i, lo ≤ x i) (hhi : ∀ i, x i ≤ hi)
    (hcap : ∀ t, |projectedCumulative w x t| ≤ L) :
    0 ≤ projectedEnergy w x ∧ projectedEnergy w x ≤ 2*(hi-lo)*L^2 := by
  have hout (t : ℝ) (ht : t ∉ Ico lo hi) : projectedCumulative w x t = 0 := by
    rcases not_and_or.mp (show ¬ (lo ≤ t ∧ t < hi) from ht) with hlt | hge
    · have hx (i : I) : ¬ x i ≤ t := fun h => hlt ((hlo i).trans h)
      simp [projectedCumulative, thresholdStep, hx]
    · have hx (i : I) : x i ≤ t := (hhi i).trans (le_of_not_gt hge)
      simp [projectedCumulative, thresholdStep, hx, hzero]
  have hi₁ := projected_cumulative_square_integrable w x hzero
  have hi₂ : Integrable ((Ico lo hi).indicator (fun _ : ℝ => L^2)) volume :=
    (integrableOn_const (C:=L^2) (by rw [Real.volume_Ico]; finiteness)).integrable_indicator measurableSet_Ico
  have hpoint (t : ℝ) :
      (projectedCumulative w x t)^2 ≤ (Ico lo hi).indicator (fun _ => L^2) t := by
    by_cases ht : t ∈ Ico lo hi
    · rw [indicator_of_mem ht]
      exact (sq_le_sq).mpr ((hcap t).trans_eq (abs_of_nonneg hL).symm)
    · rw [indicator_of_notMem ht, hout t ht]
      norm_num
  have h := integral_mono hi₁ hi₂ hpoint
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hlohi, smul_eq_mul] at h
  rw [projected_energy_identity w x hzero]
  constructor
  · exact mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))
  · linarith

end
end Vale.CompanionSmall
