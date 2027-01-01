import PairAllocationLocalCount
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- For a fixed actual allocation the number of successful global words
is bounded by the full fiber size times the product of the local
literal sign-cap probabilities over any selected genuine pairs.
This includes the odd singleton and empty even last group. -/
theorem allocated_success_product_bound {n r d t:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (a:Fin n→Fin (r/2+1))
    (G:Finset (Fin (r/2))) (L:ℝ)
    (hL:∀ j∈G,(PairM a j:ℝ)-2*t-2≤L) :
    ((univ.filter (fun w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}=>
      ¬WindowFail Set.univ t P w.val)).card:ℝ) ≤
      (Fintype.card {c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}:ℝ)*
        ∏ j∈G,signedCutCapProbability (allocatedPairPlacement a j (fun i=>(P i).val)) L := by
  classical
  let W := univ.filter (fun w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}=>
      ¬WindowFail Set.univ t P w.val)
  let B : (j:Fin (r/2+1))→Finset ({i:Fin n//a i=j}→{c:Fin r//pairGroup c=j}) :=
    Fin.lastCases univ (fun j=>if j∈G then localPairCapWords a j (fun i=>(P i).val) L else univ)
  have hmem (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}) (hw:w∈W)
      (j:Fin (r/2+1)) : allocatedWordEquiv a pairGroup w j∈B j := by
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [B]
    · by_cases hk:k∈G
      · simp only [B,Fin.lastCases_castSucc,if_pos hk]
        exact successful_allocated_word_mem_cap P a w (mem_filter.mp hw).2 k L (hL k hk)
      · simp [B,hk]
  have hcount := allocated_event_count_le a pairGroup W B hmem
  have hcast : (W.card:ℝ)≤∏ j,(B j).card := by exact_mod_cast hcount
  let C (j:Fin (r/2+1)) := Fintype.card ({i:Fin n//a i=j}→{c:Fin r//pairGroup c=j})
  have hBfull (k:Fin (r/2)) : (B k.castSucc).card =
      if k∈G then (localPairCapWords a k (fun i=>(P i).val) L).card else C k.castSucc := by
    by_cases hk:k∈G <;> simp [B,C,hk]
  have hCpair (k:Fin (r/2)) : C k.castSucc=2^(PairM a k) := by
    unfold C
    rw [Fintype.card_fun,pair_group_fiber_card]
  let p (j:Fin (r/2)) := signedCutCapProbability (allocatedPairPlacement a j (fun i=>(P i).val)) L
  have hBl (j:Fin (r/2+1)) : (B j).card≤C j := card_le_univ _
  have hcp (k:Fin (r/2)) : ((B k.castSucc).card:ℝ)=((C k.castSucc):ℝ)*(if k∈G then p k else 1) := by
    rw [hBfull]
    by_cases hk:k∈G
    · rw [if_pos hk,if_pos hk,hCpair,Nat.cast_pow,Nat.cast_ofNat]
      have hh := localPairCapWords_probability a k (fun i=>(P i).val) L
      have h := (div_eq_iff (by positivity : (2:ℝ)^(PairM a k)≠0)).mp hh
      simpa [p,mul_comm] using h
    · simp [hk]
  have hClast : (B (Fin.last (r/2))).card=C (Fin.last (r/2)) := by simp [B,C]
  have hp : (∏ j:Fin (r/2+1),(B j).card:ℝ) =
      (∏ j:Fin (r/2+1),(C j):ℝ)*(∏ j∈G,p j) := by
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,hClast]
    simp_rw [hcp]
    rw [prod_mul_distrib,← prod_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    ring
  have hC : (∏ j:Fin (r/2+1),(C j):ℝ)=
      (Fintype.card {c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}:ℝ) := by
    rw [← Nat.cast_prod]
    congr 1
    rw [Fintype.card_congr (allocatedWordEquiv a (@pairGroup r)),Fintype.card_pi]
  push_cast at hcast
  rw [hp,hC] at hcast
  exact hcast
end
end Vale.CompanionSmall
