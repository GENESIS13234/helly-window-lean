import PairAllocationRange
import PairAllocationConditionalSuccess
import PairAllocationSummation
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

noncomputable def badAllocationEvent {n r d t:ℕ} (a:Fin n→Fin (r/2+1)) (s c:ℝ) :
    Set (Fin n→Vale.Companion.Point d) :=
  {P|r/10+1≤((goodAllocatedPairs a t s).filter (fun j=>
    (fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j (10*s) c)).card}

/-- Full global success transfers by the actual linear equivalence,
not by redefining the random placement model. -/
theorem point_success_to_euclidean {n r t d:ℕ} (P:Fin n→Vale.Companion.Point d)
    (w:Fin n→Fin r)
    (success:¬WindowFail Set.univ t (fun i=>⟨P i,Set.mem_univ _⟩) w) :
    ¬WindowFail Set.univ t (fun i=>⟨WithLp.toLp 2 (P i),Set.mem_univ _⟩) w := by
  let e:ED d≃ₗ[ℝ] Vale.Companion.Point d:=WithLp.linearEquiv 2 ℝ _
  rintro ⟨D,hD,hnot⟩
  apply success
  refine ⟨D,hD,?_⟩
  rintro ⟨x,_,hall⟩
  apply hnot
  refine ⟨e.symm x,Set.mem_univ _,?_⟩
  intro a
  have hset : e.symm '' {y|∃ j,j∉D∧w j=a∧P j=y} =
      {y|∃ j,j∉D∧w j=a∧WithLp.toLp 2 (P j)=y} := by
    ext y
    constructor
    · rintro ⟨z,⟨j,hj,hc,rfl⟩,rfl⟩
      exact ⟨j,hj,hc,rfl⟩
    · rintro ⟨j,hj,hc,rfl⟩
      exact ⟨P j,⟨j,hj,hc,rfl⟩,rfl⟩
  have hh : e.symm x∈e.symm.toLinearMap '' convexHull ℝ {y|∃ j,j∉D∧w j=a∧P j=y} :=
    ⟨x,hall a,rfl⟩
  rw [LinearMap.image_convexHull] at hh
  exact hset ▸ hh

theorem good_allocation_fiber_bound {n r d t:ℕ} (P:Fin n→Vale.Companion.Point d)
    (a:Fin n→Fin (r/2+1)) (D₀ m₁ c:ℝ) (hd:2≤d) (hD:1≤D₀) (hc:0<c)
    (hsmall:Vale.Companion.SmallRange d n r t D₀ 1 (max (64*D₀^2) (max 1 m₁)))
    (hnobad:P∉badAllocationEvent (t:=t) a (Vale.Companion.excess n r t) c) :
    let m:=Vale.Companion.mean n r
    let s:=Vale.Companion.excess n r t
    let X:=univ.filter (fun w:Fin n→Fin r=>¬WindowFail Set.univ t (fun i=>⟨P i,Set.mem_univ _⟩) w)
    ((X∩allocationFiber pairGroup a).card:ℝ)≤
      Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d)*(allocationFiber pairGroup a).card := by
  classical
  intro m s X
  let Q:Fin n→↥(Set.univ:Set (ED d)):=fun i=>⟨WithLp.toLp 2 (P i),Set.mem_univ _⟩
  let G:=goodAllocatedPairs a t s
  let B:=G.filter (fun j=>(fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j (10*s) c)
  let H:=G\B
  obtain ⟨hs,hrange⟩:=allocated_pair_range hd D₀ m₁ hD a hsmall
  let e : {w:Fin n→Fin r//∀ i,pairGroup (w i)=a i} ≃ ↥(allocationFiber pairGroup a) :=
    { toFun := fun w=>⟨w.val,mem_filter.mpr ⟨mem_univ _,funext w.property⟩⟩
      invFun := fun w=>⟨w.val,fun i=>congrFun (mem_filter.mp w.property).2 i⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have he : Fintype.card {w:Fin n→Fin r//∀ i,pairGroup (w i)=a i} =
      (allocationFiber pairGroup a).card := by rw [Fintype.card_congr e,Fintype.card_coe]
  by_cases hzero:(X∩allocationFiber pairGroup a).card=0
  · rw [hzero,Nat.cast_zero]
    positivity
  obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hzero)
  have hw' := (mem_filter.mp (mem_inter.mp hw).1).2
  let w' := e.symm ⟨w,(mem_inter.mp hw).2⟩
  have hG : (r:ℝ)/5≤G.card :=
    allocated_success_many_pairs Q a w' hsmall.2.1 (point_success_to_euclidean P w hw')
  have hB : B.card≤r/10 := by
    have h : ¬r/10+1≤B.card := hnobad
    omega
  have hB' : (B.card:ℝ)≤(r:ℝ)/10 := by
    have h : B.card*10≤r := by omega
    have h': (B.card:ℝ)*10≤r:=by exact_mod_cast h
    linarith
  have hH : (r:ℝ)/10≤H.card := by
    have hh : H.card+B.card=G.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hh':(H.card:ℝ)+B.card=G.card := by exact_mod_cast hh
    linarith
  have hHG : H⊆G:=sdiff_subset
  have hprod := allocated_success_product_bound Q a H (10*s)
    (fun j hj=>(hrange j (hHG hj)).2.2.2.2.1)
  let p (j:Fin (r/2)):=signedCutCapProbability (allocatedPairPlacement a j (fun i=>(Q i).val)) (10*s)
  have hp (j:Fin (r/2)) (hj:j∈H) : p j≤Real.exp (-c*(m/(10*s)^2)^d) := by
    have hnb : j∉B := (mem_sdiff.mp hj).2
    have hng : ¬(fun i:PairFiber a j=>P i.val)∈allocatedPairBadEvent a j (10*s) c := by
      intro h
      exact hnb (mem_filter.mpr ⟨hHG hj,h⟩)
    have h : p j≤Real.exp (-c*((PairM a j:ℝ)/(10*s)^2)^d) := by
      apply le_of_not_gt
      exact hng
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hm : 0≤m := by dsimp [m,Vale.Companion.mean];positivity
    have hpower := pow_le_pow_left₀ (by positivity : 0≤m/(10*s)^2)
      (div_le_div_of_nonneg_right (hrange j (hHG hj)).1 (sq_nonneg _)) d
    nlinarith only [mul_le_mul_of_nonneg_left hpower hc.le]
  have hpn (j:Fin (r/2)) : 0≤p j := by unfold p signedCutCapProbability;positivity
  have hpall : ∏ j∈H,p j≤Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d) := by
    calc
      _ ≤ ∏ j∈H,Real.exp (-c*(m/(10*s)^2)^d) :=
        by
          gcongr
          · exact fun j _=>hpn j
          · exact hp _ (by assumption)
      _ = Real.exp (-c*(m/(10*s)^2)^d*H.card) := by
        rw [prod_const,← Real.exp_nat_mul];congr 1;ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm : 0≤m := by dsimp [m,Vale.Companion.mean]; positivity
        have hnn : 0≤c*(m/(10*s)^2)^d := mul_nonneg hc.le (pow_nonneg (div_nonneg hm (sq_nonneg _)) _)
        nlinarith only [mul_le_mul_of_nonneg_left hH hnn]
  let W:=univ.filter (fun w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}=>¬WindowFail Set.univ t Q w.val)
  have hcard : (X∩allocationFiber pairGroup a).card≤W.card := by
    rw [← Fintype.card_coe,← Fintype.card_coe W]
    apply Fintype.card_le_of_injective (fun w:↥(X∩allocationFiber pairGroup a)=>
      (⟨e.symm ⟨w.val,(mem_inter.mp w.property).2⟩,mem_filter.mpr ⟨mem_univ _,point_success_to_euclidean P w.val (mem_filter.mp (mem_inter.mp w.property).1).2⟩⟩:↥W))
    intro u v huv
    apply Subtype.ext
    exact congrArg (fun x:↥W=>x.val.val) huv
  calc
    _ ≤ (W.card:ℝ) := by exact_mod_cast hcard
    _ ≤ (Fintype.card {w:Fin n→Fin r//∀ i,pairGroup (w i)=a i}:ℝ)*∏ j∈H,p j := hprod
    _ ≤ _ := by rw [he,mul_comm (Real.exp _)];exact mul_le_mul_of_nonneg_left hpall (by positivity)
end
end Vale.CompanionSmall
