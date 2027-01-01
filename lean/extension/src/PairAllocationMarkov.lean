import RandomPairFinal
namespace Vale.CompanionSmall
open Finset MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Conditional bad-allocation mass. The advertised exceptional sets
need not be measurable: measurable hulls with exactly their outer
measure are used before applying Markov. -/
theorem allocation_bad_mass_markov {Ω J:Type*} [MeasurableSpace Ω] [Fintype J]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (w:J→ℝ) (hw:∀ j,0≤w j)
    (hsum:∑ j,w j≤1) (E:J→Set Ω) (ε:ℝ) (hε:0<ε)
    (hE:∀ j,μ.real (E j)≤ε^2) :
    μ {x | ε < ∑ j, w j*(if x∈E j then (1:ℝ) else 0)}≤ENNReal.ofReal ε := by
  classical
  let F (j:J) := toMeasurable μ (E j)
  let f (x:Ω) := ∑ j,w j*(F j).indicator (fun _=>1) x
  have hF (j:J):MeasurableSet (F j) := measurableSet_toMeasurable _ _
  have hFμ (j:J):μ.real (F j)=μ.real (E j) := by rw [Measure.real,measure_toMeasurable];rfl
  have hf : Integrable f μ := by
    apply integrable_finsetSum
    intro j _
    exact (((integrable_const (μ:=μ) (1:ℝ)).indicator (hF j)).const_mul (w j))
  have hfn (x:Ω):0≤f x := by
    unfold f
    apply sum_nonneg
    intro j _
    apply mul_nonneg (hw j)
    rw [indicator_apply]
    split <;> norm_num
  have hpoint (x:Ω): (∑ j,w j*(if x∈E j then (1:ℝ) else 0))≤f x := by
    unfold f
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw j)
    by_cases h:x∈E j
    · have hh : x∈F j := subset_toMeasurable μ _ h
      simp [h,hh]
    · rw [if_neg h,indicator_apply]
      split <;> norm_num
  have hmean : (∫ x,f x ∂μ)≤ε^2 := by
    unfold f
    rw [integral_finsetSum univ (fun j _=>(((integrable_const (μ:=μ) (1:ℝ)).indicator (hF j)).const_mul (w j)))]
    simp_rw [integral_const_mul,integral_indicator_const (1:ℝ) (hF _),smul_eq_mul,mul_one,hFμ]
    calc
      _ ≤ ∑ j,w j*ε^2 := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hE j) (hw j))
      _ = (∑ j,w j)*ε^2 := by rw [sum_mul]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsum (sq_nonneg ε)
  let A := {x | ε < ∑ j,w j*(if x∈E j then (1:ℝ) else 0)}
  have hM := (hf.const_mul ε⁻¹).measure_le_integral
    (ae_of_all _ (fun x=>mul_nonneg (inv_nonneg.mpr hε.le) (hfn x)))
    (s:=A) (fun x hx=>by
      have hx' := (hpoint x).trans_lt' hx
      change 1≤ε⁻¹*f x
      rw [inv_mul_eq_div,le_div_iff₀ hε,one_mul]
      exact hx'.le)
  rw [integral_const_mul] at hM
  refine hM.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ ε⁻¹*ε^2 := mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr hε.le)
    _ = _ := by field_simp
end
end Vale.CompanionSmall
