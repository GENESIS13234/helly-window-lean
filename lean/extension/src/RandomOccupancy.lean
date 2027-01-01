import CompanionTargets
import Mathlib.Probability.Moments.SubGaussian
namespace Vale.CompanionSmall
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Independent iid labels: exact finite product measure exponential lower tail
for a count of points in any measurable set. No geometric assumptions. -/
theorem iid_count_lower_tail {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsProbabilityMeasure μ] (B:Set X) (hB:MeasurableSet B)
    (n:ℕ) (hn:0<n) (p₀:ℝ) (hp₀:0<p₀) (hp:p₀≤μ.real B) :
    (Measure.pi (fun _:Fin n=>μ)).real
      {ω | ((univ.filter (fun i=>ω i∈B)).card:ℝ) ≤ p₀*n/2}
      ≤ Real.exp (-(p₀^2)*(n:ℝ)/8) := by
  classical
  let ν := Measure.pi (fun _:Fin n=>μ)
  let p := μ.real B
  let f : X→ℝ := B.indicator (fun _=>1)
  let g : X→ℝ := fun x=>p-f x
  let Z (i:Fin n) (ω:Fin n→X) := g (ω i)
  have hp0 : 0≤p := ENNReal.toReal_nonneg
  have hp1 : p≤1 := by
    change (μ B).toReal ≤ 1
    have h := ENNReal.toReal_mono (by simp : μ Set.univ ≠ ⊤) (measure_mono (subset_univ B))
    simpa using h
  have hf:Measurable f := measurable_const.indicator hB
  have hg:Measurable g := measurable_const.sub hf
  have hf_range (x:X) : f x∈Icc (0:ℝ) 1 := by
    by_cases hx:x∈B <;> simp [f,hx]
  have hind : iIndepFun Z ν := iIndepFun_pi (fun _=>hg.aemeasurable)
  have hsubG (i:Fin n) : HasSubgaussianMGF (Z i) 1 ν := by
    have hmeas : Measurable (Z i) := hg.comp (measurable_pi_apply i)
    have hbd : ∀ᵐ ω ∂ν,Z i ω∈Icc (-1:ℝ) 1 := ae_of_all _ (fun ω=>by
      obtain ⟨h₁,h₂⟩:=hf_range (ω i)
      exact ⟨by dsimp [Z,g];linarith,by dsimp [Z,g];linarith⟩)
    have hμ : ∫ ω,Z i ω ∂ν=0 := by
      let A := (fun ω:Fin n→X=>ω i) ⁻¹' B
      have hA : MeasurableSet A := hB.preimage (measurable_pi_apply i)
      have hv : ν.real A = p := by
        change (ν A).toReal = (μ B).toReal
        congr 1
        have h := (measurePreserving_eval (fun _:Fin n=>μ) i).map_eq
        rw [← h,Measure.map_apply (measurable_pi_apply i) hB]
      have he (ω:Fin n→X) : Z i ω=p-A.indicator (fun _=>1) ω := by
        by_cases hx:ω i∈B <;> simp [Z,g,f,A,hx]
      simp_rw [he]
      rw [integral_sub (integrable_const _) ((integrable_const (μ:=ν) (1:ℝ)).indicator hA),integral_const,
        integral_indicator_const (1:ℝ) hA]
      have huniv : ν.real Set.univ=1 := by change (ν Set.univ).toReal=1; rw [measure_univ]; norm_num
      simp [huniv,hv]
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas.aemeasurable hbd hμ
    norm_num at h
    exact h
  let ε := p₀*n/2
  have hε:0≤ε := by dsimp [ε];positivity
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c:=fun _=>1)
    (s:=univ) (fun i _=>hsubG i) hε
  have hset : {ω:Fin n→X | ((univ.filter (fun i=>ω i∈B)).card:ℝ)≤p₀*n/2} ⊆
      {ω | ε≤∑ i,Z i ω} := by
    intro ω hω
    have hsum : (∑ i,Z i ω) = n*p-((univ.filter (fun i=>ω i∈B)).card:ℝ) := by
      dsimp [Z,g]
      rw [sum_sub_distrib]
      have h1:(∑ _i:Fin n,p)=n*p := by simp [nsmul_eq_mul]
      have h2:(∑ i:Fin n,f (ω i))=((univ.filter (fun i=>ω i∈B)).card:ℝ) := by
        simp only [f,indicator_apply]
        rw [← sum_filter]
        simp
      rw [h1,h2]
    rw [Set.mem_setOf_eq] at hω ⊢
    rw [hsum]
    dsimp [ε]
    have hnp := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤n by positivity)
    nlinarith
  have hmono := (measureReal_mono (μ:=ν) hset).trans htail
  change ν.real _≤_ at hmono
  have he : -ε^2 / (2*∑ _i:Fin n,(1:ℝ)) = -p₀^2*n/8 := by
    dsimp [ε]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hcalc : -ε^2 / (2*(n:ℝ)) = -(p₀^2*n)/8 := by
    simpa [nsmul_eq_mul] using he
  simpa [hcalc,nsmul_eq_mul] using hmono
end
end Vale.CompanionSmall
