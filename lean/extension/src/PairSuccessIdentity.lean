import PairAllocationExceptionOnly
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable
theorem success_probability_count {d n r t:ℕ} (hr:0<r) (P:Fin n→Vale.Companion.Point d) :
    Vale.Companion.euclideanPlacementProbability d n r t P =
    ((univ.filter (fun w:Fin n→Fin r=>¬WindowFail Set.univ t (fun i=>⟨P i,Set.mem_univ _⟩) w)).card:ℝ)/
      Fintype.card (Fin n→Fin r) := by
  classical
  let Q:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)):=fun i=>⟨P i,Set.mem_univ _⟩
  let Y := windowBad Set.univ r t n Q
  let X := univ.filter (fun w:Fin n→Fin r=>¬WindowFail Set.univ t Q w)
  have hXY : X=Yᶜ := by
    ext w
    change w∈univ.filter (fun w:Fin n→Fin r=>¬WindowFail Set.univ t Q w) ↔ w∈Yᶜ
    rw [mem_filter,mem_compl]
    have h := windowBad_spec Set.univ r t n Q w
    change w∈Y↔_ at h
    simp only [h,mem_univ,true_and]
  have hXY' : X.card+Y.card=Fintype.card (Fin n→Fin r) := by
    rw [hXY]
    exact card_compl_add_card _
  have hN : Fintype.card (Fin n→Fin r)=r^n:=by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hreal:(X.card:ℝ)+(Y.card:ℝ)=(r:ℝ)^n:=by exact_mod_cast hXY'.trans hN
  have hden : (r:ℝ)^n≠0:=pow_ne_zero _ (by exact_mod_cast hr.ne')
  unfold Vale.Companion.euclideanPlacementProbability Vale.Companion.placementProbability
  change 1-(Y.card:ℝ)/(r:ℝ)^n = (X.card:ℝ)/Fintype.card (Fin n→Fin r)
  rw [hN,Nat.cast_pow,← div_self hden,←sub_div]
  congr 1
  linarith
end
end Vale.CompanionSmall
