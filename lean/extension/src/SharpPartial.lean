import SharpChain
import CentralScale
import LagSum
import PartialPath
namespace Vale.CompanionSmall
open Finset
open Vale.CompanionPacking
noncomputable section

def chainCount (d:ℕ) : ℝ := 4*((d:ℝ)+1)*(4*((d:ℝ)+1)+2)^d

def levelBound (d j i:ℕ) : ℝ :=
  if i≤j then Real.log 4*((8:ℝ)^(j-i)+2)
  else 2/(16:ℝ)^((d+1)*(i-j)) +
      ((((d+1)*(i-j):ℕ):ℝ)*Real.log 16+2*Real.log 4)*
      (8*Real.exp (-((4:ℝ)^(i-j)/8)))

theorem level_bound_nonnegative (d j i:ℕ) : 0≤levelBound d j i := by
  unfold levelBound
  split
  · exact mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  · positivity

/-- Finite level sum with the exact optimal-exponent net cardinality. -/
theorem chain_cost_budget (d:ℕ) (hd:2≤d) :
    ∃ K:ℝ,0<K ∧ ∀ L j:ℕ, ∀ q:ℕ→ℝ,
      (∀ i,0≤q i) →
      (∀ i,q i≤chainCount d*(16:ℝ)^(d*(i+1))) →
      (∑ i∈range L,q i*levelBound d j i)≤K*(16:ℝ)^(d*j) := by
  obtain ⟨Cf,hCf,Hf⟩ := fine_level_budget d
  let C := chainCount d*(16:ℝ)^d
  have hC : 0<C := by unfold C chainCount; positivity
  let A := 3*Real.log 4
  have hA : 0<A := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨2*C*(A+Cf),by positivity,?_⟩
  intro L j q hq hqc
  let M := C*(16:ℝ)^(d*j)
  have hM : 0<M := by positivity
  have point (i:ℕ) (_hi:i∈range L) :
      q i*levelBound d j i ≤
        (if i ≤ j then (M*A)*(1/2:ℝ)^(j-i) else (M*Cf)*(1/2:ℝ)^(i-j)) := by
    by_cases hi:i≤j
    · rw [if_pos hi,levelBound,if_pos hi]
      have hq' : q i ≤ M/(16:ℝ)^(d*(j-i)) := by
        have eqj : j=i+(j-i) := by omega
        have hpow : (16:ℝ)^(d*j)=(16:ℝ)^(d*i)*(16:ℝ)^(d*(j-i)) := by
          nth_rw 1 [eqj]
          rw [Nat.mul_add,pow_add]
        have hbase : chainCount d*(16:ℝ)^(d*(i+1))=M/(16:ℝ)^(d*(j-i)) := by
          dsimp [M,C]
          rw [hpow,Nat.mul_succ,pow_add]
          field_simp
        exact (hqc i).trans_eq hbase
      calc
        _ ≤ (M/(16:ℝ)^(d*(j-i)))*(Real.log 4*((8:ℝ)^(j-i)+2)) :=
          mul_le_mul_of_nonneg_right hq' (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
        _ = M*(Real.log 4*((8:ℝ)^(j-i)+2)/(16:ℝ)^(d*(j-i))) := by ring
        _ ≤ M*(A*(1/2:ℝ)^(j-i)) := mul_le_mul_of_nonneg_left (coarse_level_budget d (j-i) (by omega)) hM.le
        _ = _ := by ring
    · rw [if_neg hi,levelBound,if_neg hi]
      have hq' : q i≤M*(16:ℝ)^(d*(i-j)) := by
        have eqi : i=j+(i-j) := by omega
        have hpow : (16:ℝ)^(d*i)=(16:ℝ)^(d*j)*(16:ℝ)^(d*(i-j)) := by
          nth_rw 1 [eqi]
          rw [Nat.mul_add,pow_add]
        have hb : chainCount d*(16:ℝ)^(d*(i+1))=M*(16:ℝ)^(d*(i-j)) := by
          dsimp [M,C]
          rw [Nat.mul_succ,pow_add,hpow]
          ring
        exact (hqc i).trans_eq hb
      let b := 2/(16:ℝ)^((d+1)*(i-j)) +
        ((((d+1)*(i-j):ℕ):ℝ)*Real.log 16+2*Real.log 4)*
        (8*Real.exp (-((4:ℝ)^(i-j)/8)))
      have hb : 0≤b := by positivity
      change q i*b≤_
      calc
        _ ≤ M*(16:ℝ)^(d*(i-j))*b := mul_le_mul_of_nonneg_right hq' hb
        _ = M*((16:ℝ)^(d*(i-j))*b) := by ring
        _ ≤ M*(Cf*(1/2:ℝ)^(i-j)) := mul_le_mul_of_nonneg_left (Hf _ (by omega)) hM.le
        _ = _ := by ring
  have H := sum_lag_bound L j (fun i=>q i*levelBound d j i) (M*A) (M*Cf) (by positivity) (by positivity) point
  change (∑ i∈range L,q i*levelBound d j i)≤2*C*(A+Cf)*(16:ℝ)^(d*j)
  dsimp [M] at H
  convert H using 1 <;> ring

/-- Exact closed trace discrepancy from bounds on all strict traces,
using the opposite strict halfspace and the full trace. -/
theorem strict_to_closed_trace {d n:ℕ} (P:Fin n→Vale.Companion.Point d) (v:Fin n→ℝ)
    (B:ℝ) (H:∀ T∈halfspaceFamily P,|∑ i∈T,v i|≤B)
    (g:Module.Dual ℝ (Vale.Companion.Point d)) (b:ℝ) :
    |∑ i∈univ.filter (fun i=>b≤g (P i)),v i|≤2*B := by
  classical
  let T := (univ:Finset (Fin n)).filter (fun i=>b≤g (P i))
  let U := (univ:Finset (Fin n)).filter (fun i=>¬b≤g (P i))
  have hU : U∈halfspaceFamily P := by
    apply (mem_halfspaceFamily P U).mpr
    refine ⟨-g,-b,?_⟩
    intro i
    simp [U,not_le]
  have hF : (univ:Finset (Fin n))∈halfspaceFamily P := by
    apply (mem_halfspaceFamily P univ).mpr
    refine ⟨0,-1,?_⟩
    simp
  have eq : ∑ i∈T,v i = (∑ i:Fin n,v i)-(∑ i∈U,v i) := by
    have h := sum_filter_add_sum_filter_not (s:=(univ:Finset (Fin n))) (fun i=>b≤g (P i)) v
    change (∑ i∈T,v i)+(∑ i∈U,v i)=∑ i:Fin n,v i at h
    linarith
  change |∑ i∈T,v i|≤2*B
  rw [eq]
  exact (abs_sub _ _).trans (by nlinarith [H univ hF,H U hU])

/-- One actual finite sharp-net chain gives partial coloring when the
central scale fits the verified deterministic code budget. -/
theorem sharp_partial_at_scale (d:ℕ) (hd:2≤d) :
    ∃ K:ℝ,0<K ∧ ∀ (n:ℕ), 20≤n → ∀ j:ℕ,
      K*(16:ℝ)^(d*j)≤(n:ℝ)*Real.log (21/20)/2 →
      ∀ P:Fin n→Vale.Companion.Point d,
      ∃ v:Fin n→ℝ, (∀ i,v i= -1 ∨ v i=0 ∨ v i=1) ∧
      4*((univ.filter (fun i=>v i=0)).card)≤3*n ∧
      ∀ g:Module.Dual ℝ (Vale.Companion.Point d), ∀ b:ℝ,
        |∑ i∈univ.filter (fun i=>b≤g (P i)),v i|≤8*Real.sqrt n/(4:ℝ)^j := by
  classical
  obtain ⟨K,hK,KB⟩ := chain_cost_budget d hd
  refine ⟨K,hK,?_⟩
  intro n hn j hj P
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
  have hav : ∑ z:J,fairAvg (cost z)≤(n:ℝ)*Real.log (21/20)/2 := by
    apply le_trans _ hj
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
  obtain ⟨u,w,hdist,hcollision⟩ := partial_increment_collision hn a Δ hΔ p cost hp hcost hr hnorm hav
  let v := partialValue u w
  have hsupport : 4*((univ.filter (fun i=>v i=0)).card)≤3*n := by
    have he : (univ.filter (fun i=>v i≠0)).card=signDist u w := by
      unfold signDist
      congr 1
      ext i
      simp [v,partial_value_nonzero_iff]
    have hsum : (univ.filter (fun i=>v i=0)).card+signDist u w=n := by
      rw [←he,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    omega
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
  have hall : ∀ T∈halfspaceFamily P, |∑ i∈T,v i|≤4*Real.sqrt n/(4:ℝ)^j := by
    intro T hT
    have H := hpath L le_rfl T (hfinal hT)
    have H2 := scale_width_sum n j L
    apply H.trans
    calc
      _ ≤ (8*Real.sqrt (n:ℝ)/(4:ℝ)^j)/2 := div_le_div_of_nonneg_right H2 (by norm_num)
      _ = _ := by ring
  refine ⟨v,partial_value_range u w,hsupport,?_⟩
  intro g b
  have H := strict_to_closed_trace P v _ hall g b
  convert H using 1 <;> ring

end
end Vale.CompanionSmall
