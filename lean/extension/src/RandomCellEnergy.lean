import GridObstruction
namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
open scoped Function InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop => p) := Classical.propDecidable
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem cell_integral_square_le {S:Set E} (hS:volume S≠⊤) (f:E→ℝ)
    (h1:IntegrableOn f S volume) (h2:IntegrableOn (fun y=>f y^2) S volume)
    (V:ℝ) (hV:0<V) (hvol:volume.real S≤V) :
    (∫ y in S,f y)^2 ≤ V*∫ y in S,f y^2 := by
  let A := ∫ y in S,f y
  let u := A/V
  let μ := volume.restrict S
  have h3 : Integrable (fun y=>2*u*f y) μ := h1.const_mul _
  have h4 : Integrable (fun _ :E=>u^2) μ := integrableOn_const hS
  have hp (y:E) : (f y-u)^2=f y^2-2*u*f y+u^2 := by ring
  have h : 0 ≤ ∫ y in S,(f y-u)^2 := integral_nonneg (fun _=>sq_nonneg _)
  simp_rw [hp] at h
  change 0≤∫ y in S, ((fun y:E=>f y^2)-(fun y:E=>2*u*f y)) y+u^2 at h
  rw [integral_add (h2.sub h3) h4] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub h2 h3,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  change 0≤(∫ y in S,f y^2)-2*u*A+volume.real S*u^2 at h
  have hmono := mul_le_mul_of_nonneg_right hvol (sq_nonneg u)
  have he : u*V=A := div_mul_cancel₀ _ hV.ne'
  have hs : (∫ y in S,f y^2) ≥ V*u^2 := by nlinarith [congrArg (fun x=>u*x) he]
  have h' := mul_le_mul_of_nonneg_left hs hV.le
  nlinarith [congrArg (fun x=>x^2) he]

theorem tentIntegral_pos : 0 < ∫ y:E,tentKernel y := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    tentKernel_continuous tentKernel_hasCompactSupport tentKernel_nonneg
  show tentKernel (0:E)≠0
  simp [tentKernel]

noncomputable def cellCoefficient (S:Set E) (x:E) : ℝ :=
  (∫ y in S,tentKernel (y-x))/(∫ y:E,tentKernel y)

theorem shifted_tent_integrable (x:E) : Integrable (fun y:E=>tentKernel (y-x)) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact tentKernel_continuous.comp (continuous_id.sub continuous_const)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 1)
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    by_contra! h
    exact hy (tentKernel_eq_zero h.le)

theorem cellCoefficient_nonneg (S:Set E) (x:E) : 0≤cellCoefficient S x := by
  exact div_nonneg (integral_nonneg (fun _=>tentKernel_nonneg _)) tentIntegral_pos.le

theorem cellCoefficient_le_one (S:Set E) (x:E) : cellCoefficient S x≤1 := by
  rw [cellCoefficient,div_le_iff₀ tentIntegral_pos,one_mul]
  have h := integral_mono_measure (Measure.restrict_le_self (s:=S)) (ae_of_all _ (fun y=>tentKernel_nonneg (y-x)))
    (shifted_tent_integrable x)
  rw [integral_sub_right_eq_self (μ:=(volume:Measure E)) tentKernel x] at h
  exact h

theorem cellCoefficient_eq_zero (S:Set E) (hS:MeasurableSet S) (x:E)
    (h:∀ y∈S,1≤‖y-x‖) : cellCoefficient S x=0 := by
  unfold cellCoefficient
  rw [setIntegral_congr_fun hS
    (fun y hy=>tentKernel_eq_zero (h y hy))]
  simp

theorem cellCoefficient_eq_one (S:Set E) (hS:MeasurableSet S) (x:E)
    (h:ball x 1⊆S) : cellCoefficient S x=1 := by
  have heq : S.indicator (fun y:E=>tentKernel (y-x)) = fun y=>tentKernel (y-x) := by
    ext y
    by_cases hy:y∈S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hn : 1≤‖y-x‖ := by
        by_contra! hh
        exact hy (h (by simpa [mem_ball,dist_eq_norm] using hh))
      rw [tentKernel_eq_zero hn]
  unfold cellCoefficient
  rw [← integral_indicator hS,heq,integral_sub_right_eq_self,div_self tentIntegral_pos.ne']

/-- Fixed-scale cell mass bound. The cells are already expressed in the
coordinates scaled by 1/r, so bounded cell volume suffices. -/
theorem disjoint_cell_energy {I J:Type*} [Fintype I] [Fintype J]
    (w:I→ℝ) (x:I→E) (S:J→Set E) (V:ℝ) (hV:0<V)
    (hm:∀ j,MeasurableSet (S j)) (hf:∀ j,volume (S j)≠⊤)
    (hv:∀ j,volume.real (S j)≤V) (hd:Pairwise (Disjoint on S)) :
    ∑ j,(∑ i,w i*cellCoefficient (S j) (x i))^2 ≤
      (V/(∫ y:E,tentKernel y)^2)*tentQuadratic w x := by
  classical
  let f : E→ℝ := fun y=>∑ i,w i*tentKernel (y-x i)
  let K := ∫ y:E,tentKernel y
  have hK:0<K := tentIntegral_pos
  have hi : Integrable f volume := by
    apply integrable_finsetSum
    intro i _
    exact (shifted_tent_integrable (x i)).const_mul _
  have hsquare : Integrable (fun y=>f y^2) volume := by
    have hpoint (y:E) : f y^2 = ∑ i,∑ j,w i*w j*(tentKernel (y-x i)*tentKernel (y-x j)) := by
      dsimp [f]
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [hpoint]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (tentCorr_pair_integrable (x i) (x j)).const_mul _
  have hcell (j:J) : (∑ i,w i*cellCoefficient (S j) (x i)) = (∫ y in S j,f y)/K := by
    dsimp [f]
    rw [integral_finsetSum univ (fun i _ => ((shifted_tent_integrable (x i)).restrict.const_mul (w i)))]
    simp_rw [integral_const_mul,cellCoefficient,← mul_div_assoc]
    change (∑ i,(w i*(∫ y in S j,tentKernel (y-x i)))/K) = _
    rw [sum_div]
  have hcell_sq (j:J) : (∑ i,w i*cellCoefficient (S j) (x i))^2 ≤
      (V/K^2)*(∫ y in S j,f y^2) := by
    rw [hcell,div_pow,div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0<K^2)).2
    have h := cell_integral_square_le (hf j) f hi.restrict hsquare.restrict V hV (hv j)
    exact h
  calc
    _ ≤ ∑ j,(V/K^2)*(∫ y in S j,f y^2) :=
      sum_le_sum (fun j _=>hcell_sq j)
    _ = (V/K^2)*(∫ y in ⋃ j,S j,f y^2) := by
      rw [← mul_sum,integral_iUnion_fintype hm hd (fun _=>hsquare.restrict)]
    _ ≤ (V/K^2)*(∫ y,f y^2) :=
      mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun _=>sq_nonneg _)) hsquare) (by positivity)
    _ = _ := by rw [← tentQuadratic_identity]

/-- A common scale exists, depending only on the finite family of acceptable
sign vectors, at which at least half have energy at most 4B/(b-a).
This avoids choosing coefficients depending on the individual sign vector. -/
theorem common_scale {I:Type*} [Fintype I] (G:Finset I) (f:I→ℝ→ℝ) (a b B:ℝ)
    (hab:a<b) (hB:0<B)
    (hi:∀ i∈G,IntegrableOn (f i) (Ioc a b) volume)
    (hn:∀ i∈G,∀ r∈Ioc a b,0≤f i r)
    (hbound:∀ i∈G, (∫ r in Ioc a b,f i r)≤B) :
    ∃ r∈Ioc a b, ((G.filter (fun i=>f i r≤4*B/(b-a))).card:ℝ)≥(G.card:ℝ)/2 := by
  classical
  by_cases hG:G.Nonempty
  · let F : ℝ→ℝ := fun r=>∑ i∈G,f i r
    let N := (G.card:ℝ)
    let M := 2*N*B/(b-a)
    have hN:0<N := by dsimp [N]; exact_mod_cast hG.card_pos
    have hM:0<M := by dsimp [M];positivity
    have hF : IntegrableOn F (Ioc a b) volume := integrable_finsetSum _ hi
    have hsum : (∫ r in Ioc a b,F r)≤N*B := by
      unfold F
      rw [integral_finsetSum G hi]
      calc
        _ ≤ ∑ _i∈G,B := sum_le_sum hbound
        _ = _ := by simp [N,nsmul_eq_mul]
    have hex : ∃ r∈Ioc a b,F r≤M := by
      by_contra! h
      have hae : ∀ᵐ r ∂volume.restrict (Ioc a b), M≤F r :=
        (ae_restrict_mem measurableSet_Ioc).mono (fun r hr=>(h r hr).le)
      have h' := integral_mono_ae (integrableOn_const (C:=M) measure_Ioc_lt_top.ne) hF hae
      change (∫ _ in Ioc a b,M)≤_ at h'
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab.le] at h'
      have he : (b-a)*M=2*N*B := by dsimp [M];field_simp [ne_of_gt (sub_pos.mpr hab)]
      rw [he] at h'
      nlinarith [h'.trans hsum,mul_pos hN hB]
    obtain ⟨r,hr,hrF⟩ := hex
    refine ⟨r,hr,?_⟩
    let bad := G.filter (fun i=>4*B/(b-a)<f i r)
    let good := G.filter (fun i=>f i r≤4*B/(b-a))
    have hbad : ((bad.card:ℝ)*(4*B/(b-a)))≤F r := by
      calc
        _ = ∑ _i∈bad,4*B/(b-a) := by simp [nsmul_eq_mul]
        _ ≤ ∑ i∈bad,f i r := sum_le_sum (fun i hi=>(mem_filter.mp hi).2.le)
        _ ≤ F r := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _=>hn i hi r hr)
    have hc : bad.card+good.card=G.card := by
      dsimp [good,bad]
      rw [show G.filter (fun i=>4*B/(b-a)<f i r)=G.filter (fun i=>¬ f i r≤4*B/(b-a)) by
        ext i; simp [not_le]]
      rw [add_comm]; exact card_filter_add_card_filter_not _
    have hbc : (bad.card:ℝ)+(good.card:ℝ)=N := by dsimp [N]; exact_mod_cast hc
    have hbnd := hbad.trans hrF
    dsimp [M] at hbnd
    have hbd : 0<b-a := sub_pos.mpr hab
    field_simp at hbnd
    nlinarith
  · have he : G=∅ := not_nonempty_iff_eq_empty.mp hG
    exact ⟨b,⟨hab,le_rfl⟩,by simp [he]⟩

theorem compensated_scaled_integral_upper (e:E) (he:‖e‖=1) :
    ∃ C:ℝ,0<C ∧ ∀ {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) (z:E) (R L:ℝ),
      0≤R → 0≤L → |∑ i,w i|≤L → ‖z‖≤R → (∀ i, ‖x i‖≤R) →
      (∀ θ:E,‖θ‖≤1→∀ t:ℝ, |projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t|≤L) →
      IntegrableOn (fun r:ℝ=>tentQuadratic (compensatedWeight w)
        (fun i=>r⁻¹ • compensatedPosition x z i)) (Ioi 0) volume ∧
      (∫ r in Ioi (0:ℝ), tentQuadratic (compensatedWeight w)
        (fun i=>r⁻¹ • compensatedPosition x z i)) ≤ C*R*L^2 := by
  obtain ⟨C,hC,hbound⟩ := euclidean_distance_energy_upper e he
  let D:=∫ r in Ioi (0:ℝ),radialGap e r
  have hD:0<D := radialGap_integral_pos e he
  refine ⟨4*D*C,by positivity,?_⟩
  intro I _ w x z R L hR hL hmass hz hx hcap
  have hnorm (i:Option I): ‖compensatedPosition x z i‖≤R := by
    cases i with
    | none => exact hz
    | some i => exact hx i
  have h := (hbound (compensatedWeight w) (compensatedPosition x z) R (2*L)
    hR (by positivity) (compensated_total w) hnorm
    (fun θ hθ t=>compensated_halfspace w x z θ t L hL hmass (hcap θ hθ t))).2
  constructor
  · exact scaledTentQuadratic_integrable _ _ (compensated_total w)
  · rw [scaledTentQuadratic_integral e he _ _ (compensated_total w)]
    calc
      _ ≤ D*(C*R*(2*L)^2) := mul_le_mul_of_nonneg_left h hD.le
      _ = _ := by ring

/-- Common-scale bound for every finite acceptable family of atomic weights.
The outside atom and arbitrary (possibly repeated) locations are allowed. -/
theorem compensated_common_scale (e:E) (he:‖e‖=1) :
    ∃ C:ℝ,0<C ∧ ∀ {I J:Type*} [Fintype I] [Fintype J]
      (G:Finset J) (w:J→I→ℝ) (x:I→E) (z:E) (R L a b:ℝ),
      0<R → 0<L → 0≤a → a<b → ‖z‖≤R → (∀ i,‖x i‖≤R) →
      (∀ j∈G, |∑ i,w j i|≤L) →
      (∀ j∈G,∀ θ:E,‖θ‖≤1→∀ t:ℝ,
        |projectedCumulative (w j) (fun i=>⟪θ,x i⟫_ℝ) t|≤L) →
      ∃ r∈Ioc a b,
        ((G.filter (fun j=>tentQuadratic (compensatedWeight (w j))
          (fun i=>r⁻¹ • compensatedPosition x z i) ≤ C*R*L^2/(b-a))).card:ℝ)≥(G.card:ℝ)/2 := by
  obtain ⟨C,hC,hbound⟩ := compensated_scaled_integral_upper e he
  refine ⟨4*C,by positivity,?_⟩
  intro I J _ _ G w x z R L a b hR hL ha hab hz hx hmass hcap
  let f (j:J) (r:ℝ) := tentQuadratic (compensatedWeight (w j))
    (fun i=>r⁻¹ • compensatedPosition x z i)
  have hsub:Ioc a b⊆Ioi 0 := fun _ hr=>ha.trans_lt hr.1
  have hi (j:J) (hj:j∈G): IntegrableOn (f j) (Ioi 0) volume :=
    (hbound (w j) x z R L hR.le hL.le (hmass j hj) hz hx (hcap j hj)).1
  have hn (j:J) (r:ℝ) : 0≤f j r := tentQuadratic_nonneg _ _
  have hB (j:J) (hj:j∈G) : (∫ r in Ioc a b,f j r)≤C*R*L^2 := by
    have h := (hbound (w j) x z R L hR.le hL.le (hmass j hj) hz hx (hcap j hj)).2
    exact (setIntegral_mono_set (hi j hj) (ae_of_all _ (hn j))
      (ae_of_all _ (fun _ h=>hsub h))).trans h
  obtain ⟨r,hr,h⟩ := common_scale G f a b (C*R*L^2) hab (by positivity)
    (fun j hj=>(hi j hj).mono_set hsub) (fun j _ r _=>hn j r) hB
  refine ⟨r,hr,?_⟩
  simpa only [f,mul_assoc] using h

end
end Vale.CompanionSmall
