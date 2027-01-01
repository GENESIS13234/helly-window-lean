import PartialPath
import CompanionBiasedLaw
namespace Vale.CompanionSmall
open Finset
noncomputable section

def discrepancyMask {n:ℕ} (u v:Fin n→Bool) (i:Fin n) : Bool := decide (u i≠v i)
def toggleMask {n:ℕ} (mask u:Fin n→Bool) (i:Fin n) : Bool :=
  if mask i then !(u i) else u i

/-- Exact independence of a fair word and the disagreement mask of
two independent fair words, as a finite bijection. -/
def maskEquiv {n:ℕ} :
    ((Fin n→Bool)×(Fin n→Bool)) ≃ ((Fin n→Bool)×(Fin n→Bool)) where
  toFun z := (discrepancyMask z.1 z.2,z.1)
  invFun z := (z.2,toggleMask z.1 z.2)
  left_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      unfold toggleMask discrepancyMask
      cases h:z.1 i <;> cases h':z.2 i <;> simp [h,h']
  right_inv z := by
    apply Prod.ext
    · funext i
      unfold toggleMask discrepancyMask
      cases h:z.1 i <;> cases h':z.2 i <;> simp [h,h']
    · rfl

def maskSupport {n:ℕ} (mask:Fin n→Bool) : Finset (Fin n) :=
  univ.filter (fun i=>mask i=true)

lemma mask_support_distance {n:ℕ} (mask u:Fin n→Bool) :
    signDist u (toggleMask mask u)=(maskSupport mask).card := by
  classical
  unfold signDist maskSupport
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  cases h:mask i <;> cases h':u i <;> simp [toggleMask,h,h']

lemma partial_on_mask {n:ℕ} (mask u:Fin n→Bool) (i:Fin n) :
    partialValue u (toggleMask mask u) i=
      if i∈maskSupport mask then signValue (u i) else 0 := by
  classical
  cases h:mask i <;> cases h':u i <;> simp [toggleMask,h,h',partialValue,signValue,maskSupport] <;> norm_num

lemma sum_partial_on_support {n:ℕ} (mask u:Fin n→Bool) (T:Finset (Fin n)) :
    ∑ i∈T,partialValue u (toggleMask mask u) i =
      ∑ i∈T∩maskSupport mask,signValue (u i) := by
  simp_rw [partial_on_mask]
  rw [←sum_filter]
  have he : T.filter (fun i=>i∈maskSupport mask)=T∩maskSupport mask := by ext i; simp
  rw [he]

/-- If a distant event has positive mass gamma among all fair pairs,
one fixed large support has a gamma fraction of good fair signs.
No conditioning or adaptive replacement is implicit in the count. -/
theorem fixed_mask_from_pair_mass {n:ℕ}
    (D:Finset ((Fin n→Bool)×(Fin n→Bool))) (γ:ℝ) (hγ:0<γ)
    (hm : γ*(2:ℝ)^(2*n)≤D.card)
    (hfar : ∀ z∈D,n/4<signDist z.1 z.2)
    (F:Finset (Finset (Fin n))) (B:ℝ)
    (hgood:∀ z∈D,∀ T∈F, |∑ i∈T,partialValue z.1 z.2 i|≤B) :
    ∃ S:Finset (Fin n), n/4<S.card ∧
      γ*(2:ℝ)^n≤(((univ:Finset (Fin n→Bool)).filter
        (fun u=>∀ T∈F, |∑ i∈T∩S,signValue (u i)|≤B)).card:ℝ) := by
  classical
  let E := D.image (maskEquiv (n:=n))
  let fibre (mask:Fin n→Bool) := univ.filter (fun u=>(mask,u)∈E)
  have hE : E.card=D.card := card_image_of_injective _ (maskEquiv.injective)
  have hsum : E.card = ∑ mask:Fin n→Bool,(fibre mask).card := by
    have he : E=(univ:Finset (Fin n→Bool)).biUnion
      (fun mask=>({mask}:Finset (Fin n→Bool))×ˢ fibre mask) := by
      ext z
      constructor
      · intro hz
        exact mem_biUnion.mpr ⟨z.1,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩
      · intro hz
        obtain ⟨mask,_,h⟩ := mem_biUnion.mp hz
        obtain ⟨h1,h2⟩ := mem_product.mp h
        have h1' : z.1=mask := mem_singleton.mp h1
        have h2' := (mem_filter.mp h2).2
        rw [←h1'] at h2'
        exact h2'
    have hd : (↑(univ:Finset (Fin n→Bool)):Set (Fin n→Bool)).PairwiseDisjoint
        (fun mask=>({mask}:Finset (Fin n→Bool))×ˢ fibre mask) := by
      intro a _ b _ hab
      apply disjoint_left.mpr
      intro z ha hb
      exact hab ((mem_singleton.mp (mem_product.mp ha).1).symm.trans (mem_singleton.mp (mem_product.mp hb).1))
    conv_lhs => rw [he,card_biUnion hd]
    simp
  obtain ⟨mask,_,hmax⟩ := exists_max_image (univ:Finset (Fin n→Bool))
      (fun mask=>(fibre mask).card) univ_nonempty
  have hmaxR : (D.card:ℝ)≤(2:ℝ)^n*(fibre mask).card := by
    rw [←hE,hsum]
    push_cast
    calc
      _ ≤ ∑ _z:Fin n→Bool,((fibre mask).card:ℝ) :=
        sum_le_sum (fun z _=>Nat.cast_le.mpr (hmax z (mem_univ _)))
      _ = _ := by simp [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  have hf : γ*(2:ℝ)^n≤(fibre mask).card := by
    apply le_of_mul_le_mul_right _ (show 0<(2:ℝ)^n by positivity)
    have h := hm.trans hmaxR
    rw [show 2*n=n+n by omega,pow_add] at h
    calc
      _ = γ*((2:ℝ)^n*(2:ℝ)^n) := by ring
      _ ≤ (2:ℝ)^n*↑((fibre mask).card) := h
      _ = _ := by ring
  have hne : (fibre mask).Nonempty := by
    apply card_pos.mp
    have h : (0:ℝ)<(fibre mask).card := (by positivity : 0<γ*(2:ℝ)^n).trans_le hf
    exact_mod_cast h
  have pairD (u) (hu:u∈fibre mask) : (u,toggleMask mask u) ∈ D := by
    have H := (mem_filter.mp hu).2
    obtain ⟨z,hz,he⟩ := mem_image.mp H
    have ee := congrArg (maskEquiv (n:=n)).symm he
    rw [Equiv.symm_apply_apply] at ee
    change z = (u,toggleMask mask u) at ee
    exact ee ▸ hz
  obtain ⟨u0,hu0⟩ := hne
  refine ⟨maskSupport mask,?_,?_⟩
  · have h := hfar _ (pairD u0 hu0)
    simpa only [mask_support_distance] using h
  · apply hf.trans
    exact_mod_cast (card_le_card (show fibre mask ⊆ univ.filter
      (fun u=>∀ T∈F, |∑ i∈T∩maskSupport mask,signValue (u i)|≤B) from by
        intro u hu
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro T hT
        have H := hgood _ (pairD u hu) T hT
        simpa [sum_partial_on_support] using H))

end
end Vale.CompanionSmall
