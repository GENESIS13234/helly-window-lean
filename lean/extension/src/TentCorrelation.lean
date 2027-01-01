import EuclideanDistanceEnergy
import Mathlib.MeasureTheory.Group.Integral

namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
noncomputable section
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem tentKernel_lipschitz_abs (x y : E) : |tentKernel x-tentKernel y| ≤ ‖x-y‖ := by
  unfold tentKernel
  calc
    _ ≤ max |(0:ℝ)-0| |(1-‖x‖)-(1-‖y‖)| := abs_max_sub_max_le_max .. 
    _ = |‖x‖-‖y‖| := by
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
      rw [show 1-‖x‖-(1-‖y‖) = ‖y‖-‖x‖ by ring,abs_sub_comm]
    _ ≤ _ := abs_norm_sub_norm_le x y

noncomputable def tentCorr (v : E) : ℝ :=
  ∫ y, tentKernel y * tentKernel (y-v)

theorem tentCorr_integrable (v : E) :
    Integrable (fun y : E => tentKernel y * tentKernel (y-v)) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact tentKernel_continuous.mul (tentKernel_continuous.comp (continuous_id.sub continuous_const))
  · exact tentKernel_hasCompactSupport.mul_right

theorem tentCorr_nonneg (v:E) : 0 ≤ tentCorr v :=
  integral_nonneg fun _ => mul_nonneg (tentKernel_nonneg _) (tentKernel_nonneg _)

theorem tentCorr_zero_pos : 0 < tentCorr (0:E) := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
  · exact tentKernel_continuous.mul (tentKernel_continuous.comp (continuous_id.sub continuous_const))
  · exact tentKernel_hasCompactSupport.mul_right
  · exact fun y => mul_nonneg (tentKernel_nonneg _) (tentKernel_nonneg _)
  · change tentKernel (0:E) * tentKernel (0-0:E) ≠ 0
    simp [tentKernel]

theorem tentCorr_eq_zero {v:E} (hv : 2 ≤ ‖v‖) : tentCorr v = 0 := by
  unfold tentCorr
  have hp (y:E) : tentKernel y * tentKernel (y-v) = 0 := by
    by_cases h : 1 ≤ ‖y‖
    · simp [tentKernel_eq_zero h]
    · have h1 : 1 ≤ ‖y-v‖ := by
        have hh := norm_sub_le y (y-v)
        rw [show y-(y-v)=v by abel] at hh
        linarith
      simp [tentKernel_eq_zero h1]
  simp_rw [hp]
  simp

theorem tentCorr_eq_of_norm_eq (x y : E) (he : ‖x‖ = ‖y‖) :
    tentCorr x = tentCorr y := by
  let f : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x-y))ᗮ.reflection
  have hxy : f x = y := Submodule.reflection_sub he
  have h := f.measurePreserving.integral_comp f.toMeasurableEquiv.measurableEmbedding
    (fun z : E => tentKernel z * tentKernel (z-y))
  rw [← hxy] at h
  simp_rw [← map_sub, tentKernel, LinearIsometryEquiv.norm_map] at h
  simpa [tentCorr,tentKernel,hxy] using h

theorem shifted_tent_sq_integrable (v:E) :
    Integrable (fun y : E => tentKernel (y-v)^2) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (tentKernel_continuous.comp (continuous_id.sub continuous_const)).pow 2
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v 1)
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    by_contra! hn
    exact hy (by simp [tentKernel_eq_zero hn.le])

theorem tentCorr_shift_sq (v:E) :
    (∫ y : E, tentKernel (y-v)^2) = tentCorr (0:E) := by
  unfold tentCorr
  simpa only [pow_two,sub_zero] using (integral_sub_right_eq_self (μ := (volume : Measure E)) (fun y : E => tentKernel y * tentKernel y) v)

theorem tentCorr_gap_identity (v:E) :
    (∫ y : E, (tentKernel y - tentKernel (y-v))^2) = 2*(tentCorr (0:E)-tentCorr v) := by
  have h1 : Integrable (fun y : E => tentKernel y^2) volume := by
    simpa using shifted_tent_sq_integrable (0:E)
  have h2 := shifted_tent_sq_integrable v
  have h3 : Integrable (fun y : E => 2*(tentKernel y*tentKernel (y-v))) volume :=
    (tentCorr_integrable v).const_mul _
  have hp (y:E) : (tentKernel y-tentKernel (y-v))^2 =
      tentKernel y^2+tentKernel (y-v)^2-2*(tentKernel y*tentKernel (y-v)) := by ring
  simp_rw [hp]
  change (∫ y, ((fun y : E => tentKernel y^2) + (fun y : E => tentKernel (y-v)^2)) y - 2*(tentKernel y*tentKernel (y-v))) = _
  rw [integral_sub (h1.add h2) h3]
  simp only [Pi.add_apply]
  rw [integral_add h1 h2,integral_const_mul,
      tentCorr_shift_sq v]
  have h0 : (∫ y : E, tentKernel y^2) = tentCorr (0:E) := by
    simpa using tentCorr_shift_sq (0:E)
  rw [h0]
  change tentCorr (0:E) + tentCorr (0:E) - 2*tentCorr v = _
  ring

theorem tentCorr_gap_nonneg (v:E) : 0 ≤ tentCorr (0:E)-tentCorr v := by
  have h : 0 ≤ ∫ y : E, (tentKernel y-tentKernel (y-v))^2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [tentCorr_gap_identity] at h
  linarith

theorem tentCorr_gap_le (v:E) : tentCorr (0:E)-tentCorr v ≤ tentCorr (0:E) := by
  linarith [tentCorr_nonneg v]

theorem tentCorr_gap_quadratic (v:E) (hv : ‖v‖ ≤ 1) :
    tentCorr (0:E)-tentCorr v ≤ (volume.real (closedBall (0:E) 2))/2 * ‖v‖^2 := by
  let B := closedBall (0:E) 2
  have hi : Integrable (fun y : E => (tentKernel y-tentKernel (y-v))^2) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (tentKernel_continuous.sub (tentKernel_continuous.comp
          (continuous_id.sub continuous_const))).pow 2
    · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 2)
      intro y hy
      by_contra hn
      have hny : 2 < ‖y‖ := by
        simpa [mem_closedBall,dist_zero_right,not_le] using hn
      have hnz : 1 ≤ ‖y-v‖ := by
        have h := norm_add_le (y-v) v
        rw [sub_add_cancel] at h
        linarith
      exact hy (by simp [tentKernel_eq_zero (by linarith : 1≤‖y‖), tentKernel_eq_zero hnz])
  have hB : Integrable (B.indicator (fun _ => ‖v‖^2)) volume :=
    (integrableOn_const (isCompact_closedBall (0:E) 2).measure_ne_top).integrable_indicator measurableSet_closedBall
  have hp (y:E) : (tentKernel y-tentKernel (y-v))^2 ≤ B.indicator (fun _ => ‖v‖^2) y := by
    by_cases hy : y∈B
    · rw [indicator_of_mem hy]
      have h := tentKernel_lipschitz_abs y (y-v)
      rw [show y-(y-v)=v by abel] at h
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg v)])
    · rw [indicator_of_notMem hy]
      have hny : 2 < ‖y‖ := by simpa [B,mem_closedBall,dist_zero_right,not_le] using hy
      have hnz : 1 ≤ ‖y-v‖ := by
        have h := norm_add_le (y-v) v
        rw [sub_add_cancel] at h
        linarith
      simp [tentKernel_eq_zero (by linarith : 1≤‖y‖), tentKernel_eq_zero hnz]
  have h := integral_mono hi hB hp
  rw [tentCorr_gap_identity, integral_indicator measurableSet_closedBall,
    setIntegral_const,smul_eq_mul] at h
  change 2*(tentCorr (0:E)-tentCorr v) ≤ _ at h
  linarith [h]

theorem tentCorr_lipschitz_abs (x y:E) :
    |tentCorr x-tentCorr y| ≤ (∫ z:E, tentKernel z)*‖x-y‖ := by
  have h1 := tentCorr_integrable x
  have h2 := tentCorr_integrable y
  have h3 : Integrable (fun z : E => tentKernel z*‖x-y‖) volume :=
    tentKernel_integrable.mul_const _
  unfold tentCorr
  rw [← integral_sub h1 h2, ← integral_mul_const]
  have h := norm_integral_le_integral_norm (f:=fun z : E => tentKernel z*tentKernel (z-x) -
       tentKernel z*tentKernel (z-y)) (μ:=volume)
  rw [Real.norm_eq_abs] at h
  apply h.trans
  apply integral_mono (h1.sub h2).norm h3
  intro z
  change |tentKernel z*tentKernel (z-x)-tentKernel z*tentKernel (z-y)| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (tentKernel_nonneg z)]
  apply mul_le_mul_of_nonneg_left _ (tentKernel_nonneg z)
  have hh := tentKernel_lipschitz_abs (z-x) (z-y)
  rw [show z-x-(z-y) = y-x by abel,norm_sub_rev] at hh
  exact hh

theorem tentCorr_continuous : Continuous (tentCorr : E → ℝ) := by
  let c : NNReal := ⟨∫ z:E, tentKernel z, integral_nonneg tentKernel_nonneg⟩
  have h : LipschitzWith c (tentCorr : E → ℝ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact tentCorr_lipschitz_abs x y
  exact h.continuous

end
end Vale.CompanionSmall
