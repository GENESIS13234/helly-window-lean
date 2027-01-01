import RandomPairFinal
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

def colourPairLabels {n r:ℕ} (colour:Fin n→Fin r) (a b:Fin r) : Finset (Fin n) :=
  univ.filter (fun j=>colour j=a∨colour j=b)

/-- Each occurrence in the pair remains a distinct labelled occurrence. -/
noncomputable def pairLabelEquiv {n r:ℕ} (colour:Fin n→Fin r) (a b:Fin r) :
    Fin (colourPairLabels colour a b).card ≃ ↥(colourPairLabels colour a b) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

noncomputable def pairPlacement {n r d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) (a b:Fin r) : Fin (colourPairLabels colour a b).card→ED d :=
  fun i=>(P (pairLabelEquiv colour a b i).val).val

noncomputable def pairSigns {n r:ℕ} (colour:Fin n→Fin r) (a b:Fin r) :
    Fin (colourPairLabels colour a b).card→Bool :=
  fun i=>decide (colour (pairLabelEquiv colour a b i).val=a)

theorem cutWrong_mem_iff_pair {n r d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) (a b:Fin r) (H:Set (ED d)) (j:Fin n) :
    j∈cutWrong P colour a b H ↔
      (colour j=a ∧ (P j).val∉H)∨(colour j=b ∧ (P j).val∈H) := by
  simp [cutWrong,mem_hits_iff_grid]

theorem pair_correlation_count {n r d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) {a b:Fin r} (hab:a≠b) (θ:ED d) (t:ℝ) :
    2*projectedCumulative (fun i=>if pairSigns colour a b i then (1:ℝ) else -1)
      (fun i=>⟪θ,pairPlacement P colour a b i⟫_ℝ) t
      -(∑ i,if pairSigns colour a b i then (1:ℝ) else -1) =
    ((cutWrong P colour b a {y|⟪θ,y⟫_ℝ≤t}).card:ℝ)-
    (cutWrong P colour a b {y|⟪θ,y⟫_ℝ≤t}).card := by
  classical
  let S := colourPairLabels colour a b
  let H : Set (ED d):={y|⟪θ,y⟫_ℝ≤t}
  let left := cutWrong P colour b a H
  let right := cutWrong P colour a b H
  let e := pairLabelEquiv colour a b
  have hlsub : left⊆S := by
    intro i hi
    have h := (cutWrong_mem_iff_pair P colour b a H i).mp hi
    apply mem_filter.mpr
    exact ⟨mem_univ _,h.elim (fun h=>Or.inr h.1) (fun h=>Or.inl h.1)⟩
  have hrsub : right⊆S := by
    intro i hi
    have h := (cutWrong_mem_iff_pair P colour a b H i).mp hi
    apply mem_filter.mpr
    exact ⟨mem_univ _,h.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)⟩
  let w (i:Fin S.card):ℝ := if pairSigns colour a b i then 1 else -1
  let T (i:Fin S.card):ℝ := thresholdStep ⟪θ,pairPlacement P colour a b i⟫_ℝ t
  have hpoint (i:Fin S.card) : w i*(2*T i-1)=
      (if (e i).val∈left then (1:ℝ) else 0) -
      (if (e i).val∈right then (1:ℝ) else 0) := by
    have hj:(colour (e i).val=a∨colour (e i).val=b) := (mem_filter.mp (e i).prop).2
    rcases hj with ha|hb
    · have hb' : colour (e i).val≠b := fun h=>hab (ha.symm.trans h)
      change colour (pairLabelEquiv colour a b i).val=a at ha
      change colour (pairLabelEquiv colour a b i).val≠b at hb'
      by_cases hH:⟪θ,(P (e i).val).val⟫_ℝ≤t
      · change ⟪θ,(P (pairLabelEquiv colour a b i).val).val⟫_ℝ≤t at hH
        norm_num [w,T,pairSigns,pairPlacement,e,thresholdStep,left,right,cutWrong_mem_iff_pair,H,ha,hb',hab,hH]
      · change ¬⟪θ,(P (pairLabelEquiv colour a b i).val).val⟫_ℝ≤t at hH
        norm_num [w,T,pairSigns,pairPlacement,e,thresholdStep,left,right,cutWrong_mem_iff_pair,H,ha,hb',hab,hH]
    · have ha' : colour (e i).val≠a := fun h=>hab (h.symm.trans hb)
      change colour (pairLabelEquiv colour a b i).val=b at hb
      change colour (pairLabelEquiv colour a b i).val≠a at ha'
      by_cases hH:⟪θ,(P (e i).val).val⟫_ℝ≤t
      · change ⟪θ,(P (pairLabelEquiv colour a b i).val).val⟫_ℝ≤t at hH
        norm_num [w,T,pairSigns,pairPlacement,e,thresholdStep,left,right,cutWrong_mem_iff_pair,H,hb,ha',hab.symm,hH]
      · change ¬⟪θ,(P (pairLabelEquiv colour a b i).val).val⟫_ℝ≤t at hH
        norm_num [w,T,pairSigns,pairPlacement,e,thresholdStep,left,right,cutWrong_mem_iff_pair,H,hb,ha',hab.symm,hH]
  have hcard (A:Finset (Fin n)) (hsub:A⊆S):
      (∑ i:Fin S.card,if (e i).val∈A then (1:ℝ) else 0)=(A.card:ℝ) := by
    -- Replace the sum over Fin S.card via the bijection, then the subtype sum.
    have hS : ∑ j:S, (if j.val∈A then (1:ℝ) else 0) = ∑ j∈S,(if j∈A then (1:ℝ) else 0) :=
      by
        change ∑ j∈S.attach, (if j.val∈A then (1:ℝ) else 0) = _
        exact sum_attach S (fun j:Fin n=>if j∈A then (1:ℝ) else 0)
    have hE : (∑ i:Fin S.card,if (e i).val∈A then (1:ℝ) else 0) =
        ∑ j:S, (if j.val∈A then (1:ℝ) else 0) :=
      e.sum_comp (fun j:S=>if j.val∈A then (1:ℝ) else 0)
    rw [hE,hS,← sum_filter]
    have hSA : S.filter (fun j=>j∈A)=A := by
      ext j
      simp [hsub]
    rw [hSA]
    simp
  change 2*∑ i,w i*T i - (∑ i,w i) = (left.card:ℝ)-right.card
  calc
    _ = ∑ i,w i*(2*T i-1) := by
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by simp_rw [hpoint,sum_sub_distrib,hcard left hlsub,hcard right hrsub]

theorem successful_pair_literal_cap {n r t d:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (colour:Fin n→Fin r)
    {a b:Fin r} (hab:a≠b) (success:¬WindowFail Set.univ t P colour)
    (L:ℝ) (hL:((colourPairLabels colour a b).card:ℝ)-2*t-2≤L) :
    ∀ θ:ED d,‖θ‖≤1→∀ s:ℝ,
      |2*projectedCumulative (fun i=>if pairSigns colour a b i then (1:ℝ) else -1)
        (fun i=>⟪θ,pairPlacement P colour a b i⟫_ℝ) s-
        (∑ i,if pairSigns colour a b i then (1:ℝ) else -1)|≤L := by
  intro θ _ s
  let H:Set (ED d):={y|⟪θ,y⟫_ℝ≤s}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change ⟪θ,x⟫_ℝ≤s at hx
    change ⟪θ,y⟫_ℝ≤s at hy
    change ⟪θ,a • x+b • y⟫_ℝ≤s
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (convex_Iic (𝕜:=ℝ) s) hx hy ha hb hab
  have hHc : Convex ℝ Hᶜ := by
    intro x hx y hy a b ha hb hab
    have hx' : s<⟪θ,x⟫_ℝ := lt_of_not_ge hx
    have hy' : s<⟪θ,y⟫_ℝ := lt_of_not_ge hy
    change ¬⟪θ,a • x+b • y⟫_ℝ≤s
    rw [not_le,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (convex_Ioi (𝕜:=ℝ) s) hx' hy' ha hb hab
  have h := pair_cut_bound P colour hab hH hHc success
  rw [pair_correlation_count P colour hab θ s]
  change |((cutWrong P colour b a H).card:ℝ)-(cutWrong P colour a b H).card|≤L
  have h' : |((cutWrong P colour b a H).card:ℝ)-(cutWrong P colour a b H).card| ≤
      ((colourPairLabels colour a b).card:ℝ)-2*t-2 := by exact_mod_cast h
  exact h'.trans hL
end
end Vale.CompanionSmall
