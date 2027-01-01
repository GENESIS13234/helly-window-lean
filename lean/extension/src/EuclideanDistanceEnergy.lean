import SignedDistanceEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Isotropic averaging of the exact projected-distance identity.
No polar-coordinate formula is used. -/
namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The first absolute directional moment over the Euclidean unit ball. -/
noncomputable def directionMoment (x : E) : ℝ :=
  ∫ θ in closedBall (0:E) 1, |⟪θ,x⟫_ℝ|

private theorem directionMoment_integrable (x : E) :
    IntegrableOn (fun θ : E => |⟪θ,x⟫_ℝ|) (closedBall (0:E) 1) volume := by
  exact (continuous_id.inner continuous_const).abs.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

/-- If two vectors have equal Euclidean norm, the directional first
moments coincide by a genuine orthogonal reflection preserving volume. -/
theorem directionMoment_eq_of_norm_eq (x y : E) (he : ‖x‖ = ‖y‖) :
    directionMoment x = directionMoment y := by
  let f : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x-y))ᗮ.reflection
  have hxy : f x = y := Submodule.reflection_sub he
  have hset : f ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext z
    simp [f,mem_closedBall,dist_zero_right]
  have h := f.measurePreserving.setIntegral_preimage_emb
    f.toMeasurableEquiv.measurableEmbedding
    (fun θ : E => |⟪θ,y⟫_ℝ|) (closedBall (0:E) 1)
  rw [hset, ← hxy] at h
  simp_rw [LinearIsometryEquiv.inner_map_map] at h
  simpa [directionMoment,hxy] using h

/-- The common directional moment is exactly a constant times the
Euclidean norm; the constant does not depend on the vector. -/
theorem directionMoment_eq_norm (e x : E) (he : ‖e‖ = 1) :
    directionMoment x = ‖x‖ * directionMoment e := by
  have hn : ‖x‖ = ‖‖x‖ • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),he,mul_one]
  rw [directionMoment_eq_of_norm_eq x (‖x‖ • e) hn]
  unfold directionMoment
  simp_rw [real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg x)]
  rw [integral_const_mul]

/-- Radial tent kernel, later useful for a compact-support convolution
proof. It is continuous, nonnegative, and has support in the unit ball. -/
noncomputable def tentKernel (x : E) : ℝ := max 0 (1-‖x‖)

theorem tentKernel_nonneg (x : E) : 0 ≤ tentKernel x := le_max_left _ _

theorem tentKernel_le_one (x : E) : tentKernel x ≤ 1 := by
  unfold tentKernel
  exact max_le (by norm_num) (by linarith [norm_nonneg x])

theorem tentKernel_continuous : Continuous (tentKernel : E → ℝ) :=
  continuous_const.max (continuous_const.sub continuous_norm)

theorem tentKernel_eq_zero {x : E} (hx : 1 ≤ ‖x‖) : tentKernel x = 0 := by
  exact max_eq_left (by linarith)

theorem tentKernel_support :
    Function.support (tentKernel : E → ℝ) ⊆ closedBall (0:E) 1 := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  exact hx (tentKernel_eq_zero hn.le)

theorem tentKernel_hasCompactSupport : HasCompactSupport (tentKernel : E → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) tentKernel_support

theorem tentKernel_integrable : Integrable (tentKernel : E → ℝ) volume :=
  tentKernel_continuous.integrable_of_hasCompactSupport tentKernel_hasCompactSupport

/-- The moment constant for a unit direction is positive. The proof uses
a compactly supported continuous positive subfunction, not a normalization
assumption about spherical volume. -/
theorem directionMoment_pos (e : E) (he : ‖e‖ = 1) : 0 < directionMoment e := by
  let f : E → ℝ := fun θ => tentKernel θ * |⟪θ,e⟫_ℝ|
  have hcont : Continuous f := tentKernel_continuous.mul (continuous_id.inner continuous_const).abs
  have hcomp : HasCompactSupport f := tentKernel_hasCompactSupport.mul_right
  have hnon (x : E) : 0 ≤ f x := mul_nonneg (tentKernel_nonneg _) (abs_nonneg _)
  have hxe : f ((1/2:ℝ) • e) ≠ 0 := by
    change max 0 (1-‖(1/2:ℝ) • e‖) * |⟪(1/2:ℝ) • e,e⟫_ℝ| ≠ 0
    rw [norm_smul,Real.norm_eq_abs,he,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    norm_num
  have hpos : 0 < ∫ x, f x :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp hnon hxe
  have hfint : Integrable f volume := hcont.integrable_of_hasCompactSupport hcomp
  have hI : Integrable ((closedBall (0:E) 1).indicator (fun θ => |⟪θ,e⟫_ℝ|)) volume :=
    (directionMoment_integrable e).integrable_indicator measurableSet_closedBall
  have hle (x : E) : f x ≤ (closedBall (0:E) 1).indicator (fun θ => |⟪θ,e⟫_ℝ|) x := by
    by_cases hx : x ∈ closedBall (0:E) 1
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (abs_nonneg _) (tentKernel_le_one x)
    · rw [indicator_of_notMem hx]
      have hn : 1 ≤ ‖x‖ := (lt_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)).le
      simp [f,tentKernel_eq_zero hn]
  have h := integral_mono hfint hI hle
  rw [integral_indicator measurableSet_closedBall] at h
  exact hpos.trans_le h

/-- Signed Euclidean distance energy for finite atoms. -/
noncomputable def euclideanDistanceEnergy {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → E) : ℝ :=
  -(∑ i, ∑ j, w i*w j*‖x i-x j‖)

private theorem directional_pair_integrable {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → E) (i j : I) :
    IntegrableOn (fun θ : E => w i*w j*|⟪θ,x i-x j⟫_ℝ|)
      (closedBall (0:E) 1) volume :=
  (directionMoment_integrable (x i-x j)).const_mul _

/-- Exact integral over all directions in the ball, obtained by
reflection invariance and finite linearity. -/
theorem euclidean_energy_radial_identity {I : Type*} [Fintype I]
    (e : E) (he : ‖e‖ = 1) (w : I → ℝ) (x : I → E) :
    (∫ θ in closedBall (0:E) 1,
      projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ)) =
      directionMoment e * euclideanDistanceEnergy w x := by
  classical
  have hrow (i:I) : IntegrableOn (fun θ : E => ∑ j, w i*w j*|⟪θ,x i-x j⟫_ℝ|)
      (closedBall (0:E) 1) volume := by
    unfold IntegrableOn
    apply integrable_finsetSum
    intro j _
    exact directional_pair_integrable w x i j
  unfold projectedEnergy euclideanDistanceEnergy
  simp_rw [← inner_sub_right]
  rw [integral_neg, integral_finsetSum univ (fun i _ => hrow i)]
  have h (i:I) : (∫ θ in closedBall (0:E) 1, ∑ j, w i*w j*|⟪θ,x i-x j⟫_ℝ|) =
      directionMoment e * (∑ j, w i*w j*‖x i-x j‖) := by
    rw [integral_finsetSum univ (fun j _ => directional_pair_integrable w x i j), mul_sum]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul]
    change w i*w j*directionMoment (x i-x j) = _
    rw [directionMoment_eq_norm e _ he]
    ring
  simp_rw [h]
  rw [← mul_sum]
  ring

/-- A finite zero-total Euclidean signed measure whose positions have
norm ≤R and whose halfspace cumulative masses are bounded by L has
nonnegative signed-distance energy and an upper bound C*R*L². The
constant depends only on the ambient dimension/unit-direction moment. -/
theorem euclidean_distance_energy_upper (e : E) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I]
      (w : I → ℝ) (x : I → E) (R L : ℝ),
      0 ≤ R → 0 ≤ L → (∑ i,w i = 0) → (∀ i, ‖x i‖ ≤ R) →
      (∀ θ : E, ‖θ‖ ≤ 1 → ∀ t : ℝ,
        |projectedCumulative w (fun i => ⟪θ,x i⟫_ℝ) t| ≤ L) →
      0 ≤ euclideanDistanceEnergy w x ∧
        euclideanDistanceEnergy w x ≤ C*R*L^2 := by
  let B := closedBall (0:E) 1
  let M := volume.real B
  let c := directionMoment e
  have hc : 0 < c := directionMoment_pos e he
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨(4*M+1)/c,by positivity,?_⟩
  intro I _ w x R L hR hL hzero hx hcap
  have hi : IntegrableOn (fun θ : E => projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ)) B volume := by
    unfold projectedEnergy IntegrableOn
    apply Integrable.neg
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    simpa only [inner_sub_right, IntegrableOn, B] using directional_pair_integrable w x i j
  have point (θ : E) (hθ : θ ∈ B) :
      0 ≤ projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ) ∧
        projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ) ≤ 4*R*L^2 := by
    have hn : ‖θ‖ ≤ 1 := by simpa [B,mem_closedBall,dist_zero_right] using hθ
    have hu (i:I) : |⟪θ,x i⟫_ℝ| ≤ R := by
      exact (abs_real_inner_le_norm _ _).trans
        (by simpa using mul_le_mul hn (hx i) (norm_nonneg _) (by positivity : (0:ℝ) ≤ 1))
    have hh := projected_energy_bound w (fun i => ⟪θ,x i⟫_ℝ) hzero (-R) R L
      (by linarith) hL (fun i => (abs_le.mp (hu i)).1)
      (fun i => (abs_le.mp (hu i)).2) (hcap θ hn)
    refine ⟨hh.1,?_⟩
    linarith [hh.2]
  have hae : ∀ᵐ θ ∂volume.restrict B, 0 ≤ projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ) :=
    (ae_restrict_mem measurableSet_closedBall).mono (fun θ hθ => (point θ hθ).1)
  have haeup : ∀ᵐ θ ∂volume.restrict B,
      projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ) ≤ 4*R*L^2 :=
    (ae_restrict_mem measurableSet_closedBall).mono (fun θ hθ => (point θ hθ).2)
  have hn := integral_nonneg_of_ae hae
  have hu := integral_mono_ae hi (integrableOn_const (C:=4*R*L^2)
      (isCompact_closedBall _ _).measure_ne_top) haeup
  change 0 ≤ ∫ θ in B, projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ) at hn
  change (∫ θ in B, projectedEnergy w (fun i => ⟪θ,x i⟫_ℝ)) ≤
    ∫ _ in B, (4*R*L^2) at hu
  rw [setIntegral_const,smul_eq_mul] at hu
  change M*(4*R*L^2) ≥ _ at hu
  rw [euclidean_energy_radial_identity e he w x] at hn hu
  change 0 ≤ c*euclideanDistanceEnergy w x at hn
  change c*euclideanDistanceEnergy w x ≤ M*(4*R*L^2) at hu
  constructor
  · exact nonneg_of_mul_nonneg_right hn hc
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
    have hRLS : 0 ≤ R*L^2 := by positivity
    nlinarith [hu]

end
end Vale.CompanionSmall
