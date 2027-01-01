import SharpPartial
import PairIncrementMass
import SupportCollision
namespace Vale.CompanionSmall
open Finset Vale.CompanionPacking
noncomputable section

/-- Actual quantitative fixed-support partial coloring from sharp net
codes, with density exp(-2 K 16^(d*j))/8, not merely existence. -/
theorem sharp_quantitative_support (d:ℕ) (hd:2≤d) :
    ∃ K:ℝ,0<K ∧ ∀ (n:ℕ), 40≤n → ∀ j:ℕ,
      2*K*(16:ℝ)^(d*j)≤(n:ℝ)*Real.log (21/20) →
      ∀ P:Fin n→Vale.Companion.Point d,
      ∃ S:Finset (Fin n), n/4<S.card ∧
      Real.exp (-(2*K*(16:ℝ)^(d*j)))/8*(2:ℝ)^n ≤
      (((univ:Finset (Fin n→Bool)).filter (fun u=>∀ T∈halfspaceFamily P,
        |∑ i∈T∩S,signValue (u i)|≤4*Real.sqrt n/(4:ℝ)^j)).card:ℝ) := by
  classical
  obtain ⟨K,hK,KB⟩ := chain_cost_budget d hd
  refine ⟨K,hK,?_⟩
  intro n hn j hj P
  let Lcode : ℝ := 2*K*(16:ℝ)^(d*j)
  have hLcode : 0<Lcode := by dsimp [Lcode]; positivity
  have hn0 : 0<n := by omega
  obtain ⟨G,parent,hG0,hGsub,hGcard,hparent,hend⟩ := sharp_net_chain P hn0
  let L : ℕ := n+1
  have hpos: 0<L := by dsimp [L]; omega
  have hfinal : halfspaceFamily P⊆G L := by
    apply hend
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := power_ge_nat_succ 16 (by norm_num) L
    rw [one_mul]
    change (n:ℝ)<(16:ℝ)^(n+1)
    dsimp [L] at h
    push_cast at h
    linarith
  let J := Σ i:Fin L, ↥(G (i.val+1))
  let a (z:J) (x:Fin n) := indicator z.2.val x - indicator (parent z.1.val z.2.val) x
  let Δ (z:J) := scaleWidth n j z.1.val
  let p (z:J) (k:ℤ) := if z.1.val≤j then coarseWeight k else fineWeight (scaleEps d j z.1.val) k
  let cost (z:J) (w:Fin n→Bool) :=
    let k:=nearestSymbol (Δ z) (signedSum (a z) w)
    if z.1.val≤j then coarseCost k else fineCost (scaleEps d j z.1.val) k
  have hΔ (z:J) : 0<Δ z := scale_width_pos hn0 j _
  have hp (z:J) (k:ℤ) : 0≤p z k := by
    unfold p
    split
    · exact coarse_weight_nonnegative _
    · exact fine_weight_nonnegative (scale_eps_pos d j _) (scale_eps_small d j _ (by omega)) _
  have hcost (z:J) (w:Fin n→Bool) : 0≤cost z w := by
    unfold cost
    split
    · exact coarse_cost_nonnegative _
    · exact fine_cost_nonnegative (scale_eps_pos d j _) (scale_eps_small d j _ (by omega)) _
  have hr (z:J) (w:Fin n→Bool) :
      Real.exp (-cost z w)≤p z (nearestSymbol (Δ z) (signedSum (a z) w)) := by
    dsimp only [cost,p]
    split
    · rw [coarse_exp_eq_weight]
    · exact fine_exp_le_weight (scale_eps_pos d j _) (scale_eps_small d j _ (by omega)) _
  have hnorm (z:J) :
      ∑ k∈(univ:Finset (Fin n→Bool)).image (fun w=>nearestSymbol (Δ z) (signedSum (a z) w)),p z k≤1 := by
    by_cases h:z.1.val≤j
    · simp_rw [p,if_pos h]
      exact coarse_weight_normalized _
    · simp_rw [p,if_neg h]
      exact fine_weight_normalized (scale_eps_pos d j _) (scale_eps_small d j _ (by omega)) _
  have hv (z:J) : ∑ i,(a z i)^2≤(scaleSigma n z.1.val)^2 := by
    dsimp [a]
    rw [indicator_difference_norm,scale_sigma_sq]
    exact (hparent _ _ z.2.prop).2
  have hcmean (z:J) : fairAvg (cost z)≤levelBound d j z.1.val := by
    by_cases h:z.1.val≤j
    · simp_rw [cost,if_pos h]
      rw [levelBound,if_pos h]
      have H := coarse_expected_cost (a z) (scaleSigma n z.1.val) (Δ z)
        (scale_sigma_pos hn0 _) (hΔ z) (hv z)
      have he : scaleSigma n z.1.val/Δ z = (8:ℝ)^(j-z.1.val)/2 :=
        coarse_scale_ratio hn0 h
      rw [he] at H
      exact H.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤8) (j-z.1.val)])
        (Real.log_nonneg (by norm_num)))
    · have hi:j < z.1.val := lt_of_not_ge h
      simp_rw [cost,if_neg h]
      rw [levelBound,if_neg h]
      have ⟨hs,he⟩ := fine_scale_square (n:=n) hn0 hi
      have H := fine_expected_cost (a z) (scaleSigma n z.1.val) (Δ z) (scaleEps d j z.1.val)
        (scale_sigma_pos hn0 _) (hΔ z) (hv z) hs
        (scale_eps_pos d j _) (scale_eps_small d j _ hi)
      change _ ≤ 2*scaleEps d j z.1.val +
        (-Real.log (scaleEps d j z.1.val)+2*Real.log 4)*
          (8*Real.exp (-( (scaleWidth n j z.1.val)^2/(32*(scaleSigma n z.1.val)^2)))) at H
      rw [he,scale_eps_log] at H
      simpa only [scaleEps,div_eq_mul_inv,one_mul] using H
  have hav : ∑ z:J,fairAvg (cost z)≤Lcode/2 := by
    have hKscale : K*(16:ℝ)^(d*j)=Lcode/2 := by dsimp [Lcode]; ring
    rw [←hKscale]
    calc
      _ ≤ ∑ z:J,levelBound d j z.1.val := sum_le_sum (fun z _=>hcmean z)
      _ = ∑ i:Fin L,((G (i.val+1)).card:ℝ)*levelBound d j i.val := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro i _
        simp [Fintype.card_coe,nsmul_eq_mul]
      _ = ∑ i∈range L,((G (i+1)).card:ℝ)*levelBound d j i := by
        exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>((G (i+1)).card:ℝ)*levelBound d j i) L
      _ ≤ _ := KB L j (fun i=>(G (i+1)).card) (fun _=>by positivity)
        (fun i=>by simpa [chainCount] using hGcard (i+1))
  obtain ⟨D,hmass,Hcol⟩ := quantitative_partial_increment_pairs hn a Δ hΔ p cost hp hcost hr hnorm
    Lcode hLcode hj hav
  have hpair (z:(Fin n→Bool)×(Fin n→Bool)) (hz:z∈D) :
      ∀ T∈halfspaceFamily P, |∑ i∈T,partialValue z.1 z.2 i|≤4*Real.sqrt n/(4:ℝ)^j := by
    let u := z.1
    let w := z.2
    let v := partialValue u w
    have hcollision (i:J) : |signedSum (a i) u-signedSum (a i) w|≤Δ i := (Hcol z hz).2 i
    have inc_eq (z:J) :
        (∑ i∈z.2.val,v i)-(∑ i∈parent z.1.val z.2.val,v i)=
          (signedSum (a z) u-signedSum (a z) w)/2 := by
      rw [←partial_value_weighted]
      dsimp [a,v]
      simp_rw [sub_mul,indicator,ite_mul,zero_mul,one_mul]
      rw [sum_sub_distrib,sum_ite_mem,sum_ite_mem]
      simp
    have hpath (m:ℕ) (hm:m≤L) (T:Finset (Fin n)) (hT:T∈G m) :
        |∑ i∈T,v i| ≤ (∑ i∈range m,scaleWidth n j i)/2 := by
      induction m generalizing T with
      | zero =>
        rw [hG0,mem_singleton] at hT
        subst T
        simp
      | succ m ih =>
        let z:J := ⟨⟨m,by omega⟩,⟨T,hT⟩⟩
        have hPar := (hparent m T hT).1
        have H := ih (by omega) _ hPar
        have HH := hcollision z
        have he := inc_eq z
        change (∑ i∈T,v i)-(∑ i∈parent m T,v i)= _ at he
        have he' : |(∑ i∈T,v i)-(∑ i∈parent m T,v i)|≤scaleWidth n j m/2 := by
          rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact div_le_div_of_nonneg_right (hcollision z) (by norm_num)
        have ht : |∑ i∈T,v i|≤ |(∑ i∈T,v i)-(∑ i∈parent m T,v i)|+|∑ i∈parent m T,v i| := by
          have h := abs_add_le ((∑ i∈T,v i)-(∑ i∈parent m T,v i)) (∑ i∈parent m T,v i)
          simpa only [sub_add_cancel] using h
        rw [sum_range_succ]
        linarith
    intro T hT
    have H := hpath L le_rfl T (hfinal hT)
    have H2 := scale_width_sum n j L
    apply H.trans
    calc
      _ ≤ (8*Real.sqrt (n:ℝ)/(4:ℝ)^j)/2 := div_le_div_of_nonneg_right H2 (by norm_num)
      _ = _ := by ring
  let γ : ℝ := Real.exp (-Lcode)/8
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hmass' : γ*(2:ℝ)^(2*n) ≤ D.card := by dsimp [γ]; convert hmass using 1 <;> ring
  exact fixed_mask_from_pair_mass D γ hγ hmass' (fun z hz=>(Hcol z hz).1)
    (halfspaceFamily P) (4*Real.sqrt n/(4:ℝ)^j) hpair

end
end Vale.CompanionSmall
