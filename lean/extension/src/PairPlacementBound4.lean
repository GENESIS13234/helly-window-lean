import PairSuccessIdentity
import PairBadMassSum
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable
/-- A literal placement-success probability bound by selected good pair
products and the actual bad-allocation mass (not a proxy model). -/
theorem placement_probability_badMass {d n r t:ℕ} (P:Fin n→Vale.Companion.Point d)
    (D₀ m₁ c:ℝ) (hd:2≤d) (hD:1≤D₀) (hc:0<c)
    (hsmall:Vale.Companion.SmallRange d n r t D₀ 1 (max (64*D₀^2) (max 1 m₁))) :
    Vale.Companion.euclideanPlacementProbability d n r t P≤
      Real.exp (-(c/10)*(r:ℝ)*(Vale.Companion.mean n r/(10*Vale.Companion.excess n r t)^2)^d)+
      badMass (r:=r) (t:=t) P (Vale.Companion.excess n r t) c := by
  classical
  let Q:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)):=fun i=>⟨P i,Set.mem_univ _⟩
  let m:=Vale.Companion.mean n r
  let s:=Vale.Companion.excess n r t
  let X:=univ.filter (fun w:Fin n→Fin r=>¬WindowFail Set.univ t Q w)
  let B:=univ.filter (fun a:Fin n→Fin (r/2+1)=>P∈badAllocationEvent (t:=t) a s c)
  have hr : 0<r := by have :=hsmall.2.1;omega
  letI : Nonempty (Fin r):=⟨⟨0,hr⟩⟩
  have hlocal : ∀ a∉B, ((X∩allocationFiber pairGroup a).card:ℝ)≤
      Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d)*(allocationFiber pairGroup a).card := by
    intro a ha
    have hnb : P∉badAllocationEvent (t:=t) a s c := fun hh=>ha (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact good_allocation_fiber_bound (n:=n) (r:=r) (d:=d) (t:=t) P a D₀ m₁ c hd hD hc hsmall hnb
  have h : (X.card:ℝ)/Fintype.card (Fin n→Fin r)≤
      Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d)+∑ a∈B,allocationWeight pairGroup a := by
    refine allocation_success_bound (I:=Fin n) (C:=Fin r) (J:=Fin (r/2+1)) (@pairGroup r) X B
      (Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d)) (Real.exp_pos _).le ?_
    intro a ha
    have hh:=hlocal a ha
    convert hh using 1
    congr 1
    congr 1
    ext w
    simp only [mem_inter]
  have hB : ∑ a∈B,allocationWeight pairGroup a=badMass (r:=r) (t:=t) P s c :=
    badMass_eq_sum P s c
  calc
    _ = (X.card:ℝ)/Fintype.card (Fin n→Fin r) := success_probability_count hr P
    _ ≤ _ := h.trans_eq (congrArg (fun z:ℝ=>Real.exp (-(c/10)*(r:ℝ)*(m/(10*s)^2)^d)+z) hB)
end
end Vale.CompanionSmall
