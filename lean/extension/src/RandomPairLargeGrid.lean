import RandomPairGoodCells
import ResiduePigeonhole
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Full sign-cap probability for a fixed placement. The set of signings
is finite, with no assumption about sign-cap geometry. -/
noncomputable def signCapProbability {d n:ℕ} (x:Fin n→ED d) (L:ℝ) : ℝ :=
  ((univ.filter (fun w:Fin n→Bool=>
    |∑ i,(if w i then (1:ℝ) else -1)|≤L ∧
      ∀ θ:ED d,‖θ‖≤1 → ∀ t:ℝ,
        |projectedCumulative (fun i=>if w i then (1:ℝ) else -1)
          (fun i=>⟪θ,x i⟫_ℝ) t|≤L)).card:ℝ)/(2:ℝ)^n

theorem point_middleBox_equiv {d q:ℕ} (hq:0<q) (x:Vale.Companion.Point d) (a:Grid d q) :
    x∈middleBox a ↔ WithLp.toLp 2 x∈scaledMiddle (1/(q:ℝ)) a := by
  constructor
  · intro h k
    have h' := h k (Set.mem_univ k)
    change (((a k).val:ℝ)+1/4)/q≤x k ∧ x k≤(((a k).val:ℝ)+3/4)/q at h'
    change 1/(q:ℝ)*((a k).val+1/4)≤x k ∧ x k≤1/(q:ℝ)*((a k).val+3/4)
    convert h' using 1 <;> ring_nf
  · intro h k _
    have h' := h k
    change 1/(q:ℝ)*((a k).val+1/4)≤x k ∧ x k≤1/(q:ℝ)*((a k).val+3/4) at h'
    change (((a k).val:ℝ)+1/4)/q≤x k ∧ x k≤(((a k).val:ℝ)+3/4)/q
    convert h' using 1 <;> ring_nf

/-- Large-grid branch: the failure probability over random placements is
bounded by the bad-occupancy probability, and on good placements the fair
sign-cap probability has its exponential in q^d upper bound. -/
theorem random_pair_large_grid (d:ℕ) (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ (n q:ℕ) (L:ℝ),0<n→0<q→0<L→
      let p₀:=1/(2:ℝ)^(d+1)
      C*q*L^2 < p₀*n/(384*(3:ℝ)^d) →
      (Vale.Companion.cubePlacementMeasure d n).real
        {P | 2*Real.exp (-(q:ℝ)^d/(96*(3:ℝ)^d)) <
          signCapProbability (fun i=>WithLp.toLp 2 (P i)) L}
        ≤ (2:ℝ)^(q^d)*Real.exp (-(p₀^2)*(n:ℝ)/8) := by
  obtain ⟨C,hC,hcount⟩ := random_pair_given_good_cells d hd
  refine ⟨C,hC,?_⟩
  intro n q L hn hq hL p₀ hsmall
  let Q := (q:ℝ)^d
  let R := (3:ℝ)^d
  let v := p₀*n/(2*Q)
  have hQ:0<Q := by dsimp [Q];positivity
  have hR:0<R := by dsimp [R];positivity
  have hp₀:0<p₀ := by dsimp [p₀];positivity
  have hv:0<v := by dsimp [v];positivity
  let ν := Vale.Companion.cubePlacementMeasure d n
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d) := cube_placement_product d n
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  let good (P:Fin n→Vale.Companion.Point d) := univ.filter (fun a:Grid d q=>
    v≤((univ.filter (fun i=>P i∈middleBox a)).card:ℝ))
  let Bad : Set (Fin n→Vale.Companion.Point d) := {P| ((good P).card:ℝ)<Q/2}
  let Cube : Set (Fin n→Vale.Companion.Point d) :=
    {P|∀ i k,P i k∈Set.Icc (0:ℝ) 1}
  have hCube : MeasurableSet Cube := by
    have h : Cube=Set.pi Set.univ (fun _:Fin n=>Set.pi Set.univ (fun _:Fin d=>Set.Icc (0:ℝ) 1)) := by
      ext P
      simp only [Cube,Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies]
    rw [h]
    exact MeasurableSet.univ_pi (fun _=>MeasurableSet.univ_pi (fun _=>measurableSet_Icc))
  have hnull : ν.real Cubeᶜ=0 := by
    unfold ν Vale.Companion.cubePlacementMeasure
    change (volume.restrict Cube).real Cubeᶜ=0
    simp [Measure.restrict_apply hCube.compl,Measure.real]
  have hsub : {P | 2*Real.exp (-Q/(96*R))<signCapProbability (fun i=>WithLp.toLp 2 (P i)) L}⊆
      Bad∪Cubeᶜ := by
    intro P hP
    by_contra! hnP
    have hnotBad : P∉Bad := fun h=>hnP (Or.inl h)
    have hnotCube : P∉Cubeᶜ := fun h=>hnP (Or.inr h)
    have hgood : Q/2≤((good P).card:ℝ) := le_of_not_gt hnotBad
    have hinCube : P∈Cube := by simpa using hnotCube
    obtain ⟨r,hr⟩ := largest_fiber_bound (good P) gridResidue
    let G := @Finset.filter _ (fun a=>gridResidue a=r) (fun a=>Vale.CompanionSmall.instDecidablePred_residuePigeonhole (gridResidue a=r)) (good P)
    have hRcard : (Fintype.card (Fin d→Fin 3):ℝ)=R := by simp [R]
    rw [hRcard] at hr
    have hrG : ((good P).card:ℝ)≤R*(G.card:ℝ) := by simpa [G] using hr
    have hG : Q/(2*R)≤(G.card:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0<2*R)).mpr
      linarith
    have hmem (a:Grid d q) : a∈G ↔ a∈good P ∧ gridResidue a=r :=
      @Finset.mem_filter _ _ (fun a=>Vale.CompanionSmall.instDecidablePred_residuePigeonhole (gridResidue a=r)) (good P) a
    have hres (a:Grid d q) (ha:a∈G) (b:Grid d q) (hb:b∈G) :
        gridResidue a=gridResidue b := ((hmem a).mp ha).2.trans ((hmem b).mp hb).2.symm
    have hocc (a:Grid d q) (ha:a∈G) :
      v≤((univ.filter (fun i=>WithLp.toLp 2 (P i)∈scaledMiddle (1/(q:ℝ)) a)).card:ℝ) := by
      simp_rw [← point_middleBox_equiv hq]
      exact (mem_filter.mp ((hmem a).mp ha).1).2
    have hcrit : C*q*L^2 < (G.card:ℝ)*v/96 := by
      apply hsmall.trans_le
      calc
        _ = (Q/(2*R))*v/96 := by dsimp [v];field_simp;dsimp [R];ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hv.le) (by norm_num)
    have hPcap := hcount (fun i=>WithLp.toLp 2 (P i)) L v G hq hL hv
      (fun i k=>hinCube i k) hres hocc hcrit
    change signCapProbability (fun i=>WithLp.toLp 2 (P i)) L≤_ at hPcap
    have hbound : Real.exp (-(G.card:ℝ)/48)≤Real.exp (-Q/(96*R)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -(Q/(2*R))/48 := div_le_div_of_nonneg_right (neg_le_neg hG) (by norm_num)
        _ = _ := by ring
    exact (not_lt_of_ge (hPcap.trans (mul_le_mul_of_nonneg_left hbound (by norm_num)))) hP
  change ν.real _≤_
  calc
    _ ≤ ν.real (Bad∪Cubeᶜ) := measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ν.real Bad+ν.real Cubeᶜ := measureReal_union_le _ _
    _ = ν.real Bad := by rw [hnull,add_zero]
    _ ≤ _ := grid_occupancy_high_prob d q n hq hn
end
end Vale.CompanionSmall
