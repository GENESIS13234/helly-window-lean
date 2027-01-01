import PairAllocationExceptionOnly
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

theorem badMass_eq_sum {d n r t:ℕ} (P:Fin n→Vale.Companion.Point d) (s c:ℝ) :
    (∑ a∈univ.filter (fun a:Fin n→Fin (r/2+1)=>P∈badAllocationEvent (t:=t) a s c),allocationWeight pairGroup a)
        =badMass (r:=r) (t:=t) P s c := by
  classical
  unfold badMass
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha:P∈badAllocationEvent (t:=t) a s c
  · rw [if_pos ha,if_pos ha,mul_one]
  · rw [if_neg ha,if_neg ha,mul_zero]
end
end Vale.CompanionSmall
