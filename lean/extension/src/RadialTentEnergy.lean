import TentCorrelation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def radialGap (v:E) (r:ℝ) : ℝ :=
  tentCorr (0:E)-tentCorr (r⁻¹ • v)

theorem radialGap_nonneg (v:E) (r:ℝ) : 0 ≤ radialGap v r :=
  tentCorr_gap_nonneg _

theorem radialGap_integrable (v:E) : IntegrableOn (radialGap v) (Ioi 0) volume := by
  let A := max 1 ‖v‖
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm : Measurable (radialGap v) :=
    measurable_const.sub (tentCorr_continuous.measurable.comp (measurable_id.inv.smul measurable_const))
  have h1 : IntegrableOn (radialGap v) (Ioc 0 A) volume := by
    apply Integrable.mono (integrableOn_const (C:=tentCorr (0:E)) (measure_Ioc_lt_top.ne))
      hm.aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (radialGap_nonneg v r), Real.norm_eq_abs,
      abs_of_nonneg (tentCorr_nonneg (0:E))]
    exact tentCorr_gap_le _
  have h2 : IntegrableOn (radialGap v) (Ioi A) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hA
    let c := volume.real (closedBall (0:E) 2)/2 * ‖v‖^2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    apply Integrable.mono (hpow.const_mul c) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := hA.trans hr
    have hrn : ‖v‖ ≤ r := le_trans (le_max_right _ _) hr.le
    have hn : ‖r⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrpos), inv_mul_le_iff₀ hrpos]
      simpa using hrn
    rw [Real.norm_eq_abs,abs_of_nonneg (radialGap_nonneg v r)]
    have hq := tentCorr_gap_quadratic (r⁻¹ • v) hn
    change radialGap v r ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc (Real.rpow_nonneg hrpos.le _))]
    have heq : volume.real (closedBall (0:E) 2)/2 * ‖r⁻¹ • v‖^2 = c*r^(-2:ℝ) := by
      rw [show (-2:ℝ)=-(2:ℝ) by norm_num,Real.rpow_neg hrpos.le]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrpos)]
      dsimp [c]
      field_simp
      simp [mul_comm, mul_assoc, mul_left_comm]
    exact hq.trans_eq heq
  rw [← Ioc_union_Ioi_eq_Ioi (le_of_lt hA)]
  exact integrableOn_union.mpr ⟨h1,h2⟩

theorem radialGap_integral_pos (e:E) (he:‖e‖=1) :
    0 < ∫ r in Ioi (0:ℝ), radialGap e r := by
  have hi := radialGap_integrable e
  have hsub : Ioc (0:ℝ) (1/2) ⊆ Ioi 0 := fun _ h => h.1
  have hg (r:ℝ) (hr:r∈Ioc (0:ℝ) (1/2)) : radialGap e r = tentCorr (0:E) := by
    unfold radialGap
    have hn : 2 ≤ ‖r⁻¹ • e‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr.1),he,mul_one,← one_div,le_div_iff₀ hr.1]
      linarith [hr.2]
    rw [tentCorr_eq_zero hn,sub_zero]
  have h := setIntegral_mono_set hi (ae_of_all _ (radialGap_nonneg e))
    (ae_of_all _ (fun _ h => hsub h))
  rw [setIntegral_congr_fun measurableSet_Ioc hg, setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
    at h
  have hpos := tentCorr_zero_pos (E:=E)
  simp at h
  linarith

theorem radialGap_integral_scale (e v:E) (he:‖e‖=1) :
    (∫ r in Ioi (0:ℝ), radialGap v r) =
      ‖v‖ * ∫ r in Ioi (0:ℝ), radialGap e r := by
  by_cases hv:v=0
  · simp [hv,radialGap]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hp (r:ℝ) : radialGap v r = radialGap e (‖v‖⁻¹*r) := by
      unfold radialGap
      congr 1
      apply tentCorr_eq_of_norm_eq
      rw [norm_smul,norm_smul,he,mul_one,mul_inv_rev,inv_inv]
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg v)]
    simp_rw [hp]
    rw [integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hvpos),mul_zero,inv_inv,smul_eq_mul]

/-- The tent autocorrelation is positive definite on any finite weighted list. -/
theorem tentCorr_pair_shift (u v:E) :
    (∫ y:E, tentKernel (y-u)*tentKernel (y-v)) = tentCorr (v-u) := by
  unfold tentCorr
  have h := integral_sub_right_eq_self (μ:=(volume:Measure E))
    (fun y:E => tentKernel y*tentKernel (y-(v-u))) u
  simpa only [show ∀ y:E, y-u-(v-u)=y-v by intro y; abel] using h

theorem tentCorr_pair_integrable (u v:E) :
    Integrable (fun y:E => tentKernel (y-u)*tentKernel (y-v)) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (tentKernel_continuous.comp (continuous_id.sub continuous_const)).mul
      (tentKernel_continuous.comp (continuous_id.sub continuous_const))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall u 1)
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    by_contra! hn
    exact hy (by simp [tentKernel_eq_zero hn.le])

noncomputable def tentQuadratic {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) : ℝ :=
  ∑ i, ∑ j, w i*w j*tentCorr (x j-x i)

theorem tentQuadratic_identity {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) :
    tentQuadratic w x = ∫ y:E, (∑ i, w i*tentKernel (y-x i))^2 := by
  classical
  have hp (y:E) : (∑ i, w i*tentKernel (y-x i))^2 =
      ∑ i, ∑ j, (w i*w j)*(tentKernel (y-x i)*tentKernel (y-x j)) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hi (i j:I) : Integrable (fun y:E => w i*w j*(tentKernel (y-x i)*tentKernel (y-x j))) volume :=
    (tentCorr_pair_integrable (x i) (x j)).const_mul _
  simp_rw [hp]
  rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => hi i j))]
  unfold tentQuadratic
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,tentCorr_pair_shift]

theorem tentQuadratic_nonneg {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) :
    0 ≤ tentQuadratic w x := by
  rw [tentQuadratic_identity]
  exact integral_nonneg fun _ => sq_nonneg _

theorem tentQuadratic_diagonal {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E)
    (hsep : ∀ i j, i≠j → 2 ≤ ‖x j-x i‖) :
    tentQuadratic w x = tentCorr (0:E) * ∑ i,w i^2 := by
  classical
  unfold tentQuadratic
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [sub_self]
    ring
  · intro j _ hj
    rw [tentCorr_eq_zero (hsep i j hj.symm),mul_zero]
  · simp

theorem scaledTentQuadratic_gap {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E)
    (hzero:∑ i,w i=0) (r:ℝ) :
    tentQuadratic w (fun i=>r⁻¹ • x i) =
      -(∑ i, ∑ j,w i*w j*radialGap (x j-x i) r) := by
  classical
  unfold tentQuadratic radialGap
  simp_rw [← smul_sub, mul_sub,sum_sub_distrib]
  have hz : (∑ i, ∑ j,w i*w j*tentCorr (0:E)) = 0 := by
    simp_rw [mul_assoc]
    simp_rw [← mul_sum]
    rw [← sum_mul,hzero,zero_mul]
  rw [hz]
  ring

theorem scaledTentQuadratic_integrable {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E)
    (hzero:∑ i,w i=0) :
    IntegrableOn (fun r:ℝ => tentQuadratic w (fun i=>r⁻¹ • x i)) (Ioi 0) volume := by
  simp_rw [scaledTentQuadratic_gap w x hzero]
  apply Integrable.neg
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (radialGap_integrable (x j-x i)).const_mul _

theorem scaledTentQuadratic_integral {I:Type*} [Fintype I] (e:E) (he:‖e‖=1)
    (w:I→ℝ) (x:I→E) (hzero:∑ i,w i=0) :
    (∫ r in Ioi (0:ℝ), tentQuadratic w (fun i=>r⁻¹ • x i)) =
      (∫ r in Ioi (0:ℝ), radialGap e r) * euclideanDistanceEnergy w x := by
  classical
  have hi (i j:I) : IntegrableOn (fun r:ℝ => w i*w j*radialGap (x j-x i) r) (Ioi 0) volume :=
    (radialGap_integrable (x j-x i)).const_mul _
  simp_rw [scaledTentQuadratic_gap w x hzero]
  rw [integral_neg,integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => hi i j))]
  let D := ∫ r in Ioi (0:ℝ), radialGap e r
  have hr (i:I) : (∫ r in Ioi (0:ℝ), ∑ j,w i*w j*radialGap (x j-x i) r) =
      D * ∑ j,w i*w j*‖x i-x j‖ := by
    rw [integral_finsetSum univ (fun j _ => hi i j),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul,radialGap_integral_scale e _ he,norm_sub_rev (x j) (x i)]
    change w i*w j*(‖x i-x j‖*D) = _
    ring
  simp_rw [hr]
  unfold euclideanDistanceEnergy
  rw [← mul_sum]
  change -(D * ∑ i, ∑ j,w i*w j*‖x i-x j‖) = D * -(∑ i, ∑ j,w i*w j*‖x i-x j‖)
  ring

/-- Exact separated-atom lower bound for distance energy, with no assumptions
about arrangement of the support except pairwise separation. -/
theorem separated_atoms_energy {I:Type*} [Fintype I] (e:E) (he:‖e‖=1)
    (w:I→ℝ) (x:I→E) (hzero:∑ i,w i=0) (δ:ℝ) (hδ:0<δ)
    (hsep:∀ i j, i≠j → δ ≤ ‖x j-x i‖) :
    (δ/2)*tentCorr (0:E)*(∑ i,w i^2) ≤
      (∫ r in Ioi (0:ℝ),radialGap e r)*euclideanDistanceEnergy w x := by
  let f := fun r:ℝ => tentQuadratic w (fun i=>r⁻¹ • x i)
  have hi : IntegrableOn f (Ioi 0) volume := scaledTentQuadratic_integrable w x hzero
  have hn : ∀ r:ℝ, 0≤f r := fun _ => tentQuadratic_nonneg _ _
  have hg (r:ℝ) (hr:r∈Ioc (0:ℝ) (δ/2)) : f r = tentCorr (0:E)*∑ i,w i^2 := by
    apply tentQuadratic_diagonal
    intro i j hij
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr.1)]
    rw [← div_eq_inv_mul,le_div_iff₀ hr.1]
    linarith [hsep i j hij,hr.2]
  have h := setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ (fun _ h => h.1 : ∀ r, r∈Ioc (0:ℝ) (δ/2) → r∈Ioi (0:ℝ)))
  rw [setIntegral_congr_fun measurableSet_Ioc hg,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le (by positivity),sub_zero] at h
  change (δ/2)*(tentCorr (0:E)*∑ i,w i^2) ≤
    ∫ r in Ioi (0:ℝ), tentQuadratic w (fun i=>r⁻¹ • x i) at h
  rw [scaledTentQuadratic_integral e he w x hzero] at h
  simpa only [mul_assoc] using h

/-- Unconditional energy estimate for a separated finite atomic measure.
For separation 1/q and support radius fixed, this is the manuscript's
grid estimate ∑ w_i² ≤ const*q*L². -/
theorem separated_atoms_halfspace_energy (e:E) (he:‖e‖=1) :
    ∃ C:ℝ,0<C ∧ ∀ {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) (R L δ:ℝ),
      0≤R → 0≤L → 0<δ → (∑ i,w i=0) →
      (∀ i, ‖x i‖≤R) → (∀ i j,i≠j → δ≤‖x j-x i‖) →
      (∀ θ:E, ‖θ‖≤1 → ∀ t:ℝ,
        |projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t|≤L) →
      ∑ i,w i^2 ≤ C*R*L^2/δ := by
  obtain ⟨C,hC,hupper⟩ := euclidean_distance_energy_upper e he
  let D := ∫ r in Ioi (0:ℝ),radialGap e r
  let k := tentCorr (0:E)
  have hD:0<D := radialGap_integral_pos e he
  have hk:0<k := tentCorr_zero_pos
  refine ⟨2*D*C/k,by positivity,?_⟩
  intro I _ w x R L δ hR hL hδ hzero hx hsep hcap
  have hlow := separated_atoms_energy e he w x hzero δ hδ hsep
  have hu := (hupper w x R L hR hL hzero hx hcap).2
  change δ/2*k*(∑ i,w i^2) ≤ D*euclideanDistanceEnergy w x at hlow
  have h := hlow.trans (mul_le_mul_of_nonneg_left hu hD.le)
  apply (le_div_iff₀ hδ).2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ hk).2
  nlinarith
end
end Vale.CompanionSmall
