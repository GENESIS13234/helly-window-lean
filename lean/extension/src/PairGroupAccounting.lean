import PairSharedBudget
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Pair colors by their integer quotient by two; the last group is
a singleton if r is odd and empty otherwise. -/
def pairGroup {r:ℕ} (c:Fin r) : Fin (r/2+1) := ⟨c.val/2,by omega⟩
def pairFirst {r:ℕ} (j:Fin (r/2)) : Fin r := ⟨2*j.val,by omega⟩
def pairSecond {r:ℕ} (j:Fin (r/2)) : Fin r := ⟨2*j.val+1,by omega⟩

theorem pair_group_eq_iff {r:ℕ} (c:Fin r) (j:Fin (r/2)) :
    pairGroup c=j.castSucc ↔ c=pairFirst j∨c=pairSecond j := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    change c.val/2=j.val at h'
    have hw : c.val=2*j.val∨c.val=2*j.val+1 := by omega
    exact hw.elim (fun e=>Or.inl (Fin.ext e)) (fun e=>Or.inr (Fin.ext e))
  · rintro (h|h)
    · apply Fin.ext
      subst c
      simp [pairGroup,pairFirst]
    · apply Fin.ext
      subst c
      change (2*j.val+1)/2=j.val
      omega

theorem paired_colours_ne {r:ℕ} (j:Fin (r/2)) : pairFirst j≠pairSecond j := by
  intro h
  have h' := congrArg Fin.val h
  change 2*j.val=2*j.val+1 at h'
  omega

noncomputable def pairGroupFiberEquiv {r:ℕ} (j:Fin (r/2)) :
    {c:Fin r//pairGroup c=j.castSucc} ≃ Bool where
  toFun c := decide (c.val=pairFirst j)
  invFun b := if b then ⟨pairFirst j,(pair_group_eq_iff _ _).mpr (Or.inl rfl)⟩
    else ⟨pairSecond j,(pair_group_eq_iff _ _).mpr (Or.inr rfl)⟩
  left_inv c := by
    obtain ⟨c,hc⟩:=c
    rcases (pair_group_eq_iff c j).mp hc with h|h
    · subst c;simp
    · subst c
      have hne : pairSecond j≠pairFirst j := (paired_colours_ne j).symm
      simp [hne]
  right_inv b := by
    cases b <;> simp [paired_colours_ne j,(paired_colours_ne j).symm]

theorem pair_group_fiber_card {r:ℕ} (j:Fin (r/2)) :
    Fintype.card {c:Fin r//pairGroup c=j.castSucc}=2 := by
  rw [Fintype.card_congr (pairGroupFiberEquiv j)]
  decide

theorem pair_group_last_at_most_one {r:ℕ} :
    Fintype.card {c:Fin r//pairGroup c=Fin.last (r/2)}≤1 := by
  have hsub : Subsingleton {c:Fin r//pairGroup c=Fin.last (r/2)} := ⟨by
    intro a b
    apply Subtype.ext
    apply Fin.ext
    have h₁:=congrArg Fin.val a.prop
    have h₂:=congrArg Fin.val b.prop
    change a.val.val/2=r/2 at h₁
    change b.val.val/2=r/2 at h₂
    have ha:=a.val.isLt
    have hb:=b.val.isLt
    omega⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr hsub

/-- Exact accounting for all r≥2. From one successful colouring, at least
r/5 paired groups have M in [2(t+1),2m+8s], where s=m−t. -/
theorem good_pair_group_count {n r t d:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (colour:Fin n→Fin r) (hr:2≤r)
    (success:¬WindowFail Set.univ t P colour) :
    let s:ℝ := (n:ℝ)/r-t
    let M := fun j:Fin (r/2)=>(colourPairLabels colour (pairFirst j) (pairSecond j)).card
    ((r:ℝ)/5)≤((univ.filter (fun j=>2*(t+1)≤M j ∧ (M j:ℝ)≤2*((t:ℝ)+s)+8*s)).card:ℝ) := by
  classical
  intro s M
  let C (a:Fin r) := (univ.filter (fun i=>colour i=a)).card
  have hC (a:Fin r):t+1≤C a := colour_size_lower P colour a success
  have hM (j:Fin (r/2)) : M j=C (pairFirst j)+C (pairSecond j) := by
    let A := univ.filter (fun i=>colour i=pairFirst j)
    let B := univ.filter (fun i=>colour i=pairSecond j)
    have hd : Disjoint A B := by
      rw [disjoint_left]
      intro i hi hj
      exact paired_colours_ne j ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have he : colourPairLabels colour (pairFirst j) (pairSecond j)=A∪B := by
      ext i
      simp [colourPairLabels,A,B]
    change (colourPairLabels colour (pairFirst j) (pairSecond j)).card=A.card+B.card
    rw [he,card_union_of_disjoint hd]
  have hMlo (j:Fin (r/2)) : 2*(t+1)≤M j := by rw [hM];have h1:=hC (pairFirst j);have h2:=hC (pairSecond j);omega
  have hsumC : ∑ a,C a=n := colour_card_sum colour
  let E (a:Fin r) := (C a:ℝ)-t
  have hE (a:Fin r):0≤E a := by
    dsimp [E]
    have h:(t:ℝ)+1≤C a:=by exact_mod_cast hC a
    linarith
  have hEtotal : (∑ a,E a)=(r:ℝ)*s := by
    dsimp [E,s]
    rw [sum_sub_distrib]
    have hsum : ∑ a,(C a:ℝ)=n := by exact_mod_cast hsumC
    rw [hsum];simp [nsmul_eq_mul]
    have hr' :(0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    field_simp
  have hs:0<s := by
    have h := successful_size_lower P colour success
    have h' : (r:ℝ)*((t:ℝ)+1)≤n := by exact_mod_cast h
    have hr' :(0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    dsimp [s]
    have hh : (t:ℝ)+1≤(n:ℝ)/r := (le_div_iff₀ hr').mpr (by simpa [mul_comm] using h')
    linarith
  let A : Finset (Fin r) := univ.image (pairFirst (r:=r))
  let B : Finset (Fin r) := univ.image (pairSecond (r:=r))
  have hA : Function.Injective (pairFirst (r:=r)) := by
    intro i j h
    have h' := congrArg Fin.val h
    apply Fin.ext
    change 2*i.val=2*j.val at h'
    omega
  have hB : Function.Injective (pairSecond (r:=r)) := by
    intro i j h
    have h' := congrArg Fin.val h
    apply Fin.ext
    change 2*i.val+1=2*j.val+1 at h'
    omega
  have hdAB : Disjoint A B := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    have h := congrArg Fin.val (hi.trans hj.symm)
    change 2*i.val=2*j.val+1 at h
    omega
  have hbudget : ∑ j:Fin (r/2),((M j:ℝ)-2*(t:ℝ))≤r*s := by
    have he (j:Fin (r/2)) : (M j:ℝ)-2*(t:ℝ)=E (pairFirst j)+E (pairSecond j) := by
      rw [hM,Nat.cast_add];dsimp [E];ring
    simp_rw [he,sum_add_distrib]
    have h1 : ∑ j:Fin (r/2),E (pairFirst j)=∑ a∈A,E a := by
      rw [sum_image (fun _ _ _ _ h=>hA h)]
    have h2 : ∑ j:Fin (r/2),E (pairSecond j)=∑ a∈B,E a := by
      rw [sum_image (fun _ _ _ _ h=>hB h)]
    rw [h1,h2,← sum_union hdAB,← hEtotal]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>hE a)
  have hbad := large_pair_count M (r:ℝ) s t hs hMlo hbudget
  let good := univ.filter (fun j:Fin (r/2)=>2*(t+1)≤M j ∧ (M j:ℝ)≤2*((t:ℝ)+s)+8*s)
  have he : goodᶜ=univ.filter (fun j:Fin (r/2)=>2*((t:ℝ)+s)+8*s<(M j:ℝ)) := by
    ext j
    simp [good,not_le,hMlo]
  rw [←he] at hbad
  have hc : (good.card:ℝ)+(goodᶜ.card:ℝ)=(r/2:ℕ) := by
    exact_mod_cast (by simpa using card_add_card_compl good)
  have hrdiv : (r:ℝ)/3≤(r/2:ℕ) := by
    have h : r≤3*(r/2) := by omega
    have h' : (r:ℝ)≤3*((r/2:ℕ):ℝ) := by exact_mod_cast h
    linarith
  change (r:ℝ)/5≤good.card
  linarith
end
end Vale.CompanionSmall
