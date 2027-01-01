import PairGroupAccounting
import PairAllocationCount
namespace Vale.CompanionSmall
open Finset
open scoped InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

abbrev PairFiber {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :=
  {i:Fin n//a i=j.castSucc}
abbrev PairM {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :=
  Fintype.card (PairFiber a j)

noncomputable def pairFiberIndex {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2)) :
    Fin (PairM a j) ≃ PairFiber a j := (Fintype.equivFin _).symm

noncomputable def allocatedPairPlacement {n r d:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (P:Fin n→ED d) : Fin (PairM a j)→ED d :=
  fun i=>P (pairFiberIndex a j i).val

noncomputable def allocatedPairSigns {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (u:PairFiber a j→{c:Fin r//pairGroup c=j.castSucc}) : Fin (PairM a j)→Bool :=
  fun i=>pairGroupFiberEquiv j (u (pairFiberIndex a j i))

/-- Bijection between the allocation fiber and the subset of actual
color-word labels of the pair. -/
def pairFiberToLabel {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}) :
    PairFiber a j ≃ ↥(colourPairLabels w.val (pairFirst j) (pairSecond j)) where
  toFun i := ⟨i.val, mem_filter.mpr ⟨mem_univ _,(pair_group_eq_iff _ _).mp
      ((w.prop i.val).trans i.prop)⟩⟩
  invFun i := ⟨i.val,(w.prop i.val).symm.trans ((pair_group_eq_iff _ _).mpr
      (mem_filter.mp i.prop).2)⟩
  left_inv i := rfl
  right_inv i := rfl

theorem pairFiber_card_eq {n r:ℕ} (a:Fin n→Fin (r/2+1)) (j:Fin (r/2))
    (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}) :
    PairM a j=(colourPairLabels w.val (pairFirst j) (pairSecond j)).card := by
  unfold PairM
  rw [Fintype.card_congr (pairFiberToLabel a j w),Fintype.card_coe]

/-- The actual local word, with its allocation-indexed coordinates, is the
same pair sign assignment as the one constrained by shared tolerance,
up to a bijection of the labels. -/
theorem allocated_pair_success_cap {n r d t:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (a:Fin n→Fin (r/2+1))
    (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i})
    (success:¬WindowFail Set.univ t P w.val) (j:Fin (r/2)) (L:ℝ)
    (hL:(PairM a j:ℝ)-2*t-2≤L) :
    let u := allocatedWordEquiv a pairGroup w j.castSucc
    let signs := allocatedPairSigns a j u
    let x := allocatedPairPlacement a j (fun i=>(P i).val)
    ∀ θ:ED d,‖θ‖≤1→∀ s:ℝ,
      |2*projectedCumulative (fun i=>if signs i then (1:ℝ) else -1)
        (fun i=>⟪θ,x i⟫_ℝ) s-(∑ i,if signs i then (1:ℝ) else -1)|≤L := by
  intro u signs x
  let e : Fin (PairM a j) ≃ Fin (colourPairLabels w.val (pairFirst j) (pairSecond j)).card :=
    (pairFiberIndex a j).trans ((pairFiberToLabel a j w).trans (pairLabelEquiv w.val (pairFirst j) (pairSecond j)).symm)
  have he (i:Fin (PairM a j)) :
      (pairLabelEquiv w.val (pairFirst j) (pairSecond j) (e i)).val=(pairFiberIndex a j i).val := by
    dsimp [e]
    rw [Equiv.apply_symm_apply]
    rfl
  have hsign (i:Fin (PairM a j)) :
      signs i=pairSigns w.val (pairFirst j) (pairSecond j) (e i) := by
    change decide (w.val (pairFiberIndex a j i).val=pairFirst j)=_
    unfold pairSigns
    rw [he]
  have hx (i:Fin (PairM a j)) :
      x i=pairPlacement P w.val (pairFirst j) (pairSecond j) (e i) := by
    unfold pairPlacement
    rw [he]
    rfl
  have hL' : ((colourPairLabels w.val (pairFirst j) (pairSecond j)).card:ℝ)-2*t-2≤L := by
    rw [← pairFiber_card_eq a j w]
    exact hL
  intro θ hθ s
  have hcap := successful_pair_literal_cap P w.val (paired_colours_ne j) success L hL' θ hθ s
  simp_rw [hsign,hx]
  unfold projectedCumulative at *
  have hsum : (∑ i:Fin (PairM a j),(if pairSigns w.val (pairFirst j) (pairSecond j) (e i) then (1:ℝ) else -1)*
        thresholdStep ⟪θ,pairPlacement P w.val (pairFirst j) (pairSecond j) (e i)⟫_ℝ s) =
      ∑ i:Fin (colourPairLabels w.val (pairFirst j) (pairSecond j)).card,
        (if pairSigns w.val (pairFirst j) (pairSecond j) i then (1:ℝ) else -1)*
        thresholdStep ⟪θ,pairPlacement P w.val (pairFirst j) (pairSecond j) i⟫_ℝ s :=
        e.sum_comp (fun i : Fin (colourPairLabels w.val (pairFirst j) (pairSecond j)).card =>
          (if pairSigns w.val (pairFirst j) (pairSecond j) i then (1:ℝ) else -1)*
          thresholdStep ⟪θ,pairPlacement P w.val (pairFirst j) (pairSecond j) i⟫_ℝ s)
  have hsum' : (∑ i:Fin (PairM a j),if pairSigns w.val (pairFirst j) (pairSecond j) (e i) then (1:ℝ) else -1) =
      ∑ i:Fin (colourPairLabels w.val (pairFirst j) (pairSecond j)).card,
        if pairSigns w.val (pairFirst j) (pairSecond j) i then (1:ℝ) else -1 :=
      e.sum_comp (fun i : Fin (colourPairLabels w.val (pairFirst j) (pairSecond j)).card =>
        if pairSigns w.val (pairFirst j) (pairSecond j) i then (1:ℝ) else -1)
  rw [hsum,hsum']
  exact hcap
end
end Vale.CompanionSmall
