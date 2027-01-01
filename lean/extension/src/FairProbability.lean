import SupportCollision
import Mathlib.Tactic.FieldSimp
namespace Vale.CompanionSmall
open Finset
open scoped Classical
noncomputable section

/-- Actual finite set of fair Boolean words satisfying a predicate. -/
def fairGoodSet {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop) : Finset (I→Bool) :=
  (univ:Finset (I→Bool)).filter G

lemma mem_fairGoodSet {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop)
    (w:I→Bool) : w∈fairGoodSet G ↔ G w := by simp [fairGoodSet]

/-- Actual finite iid fair Boolean probability, for arbitrary reindexed
label domains. -/
def fairProb {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop) : ℝ :=
  ((fairGoodSet G).card:ℝ)/(2:ℝ)^(Fintype.card I)

theorem fair_prob_card {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop) :
    fairProb G=(((univ:Finset (I→Bool)).filter G).card:ℝ)/(2:ℝ)^(Fintype.card I) := rfl

theorem fair_prob_sum {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop) :
    fairProb G=(∑ w:I→Bool,if G w then (1:ℝ) else 0)/(2:ℝ)^(Fintype.card I) := by
  rw [fair_prob_card,sum_boole]

theorem fair_prob_mono {I:Type*} [Fintype I] [DecidableEq I] {G H:(I→Bool)→Prop}
    (h:∀ w,G w→H w) : fairProb G≤fairProb H := by
  unfold fairProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (fun w hw=>(mem_fairGoodSet H w).mpr (h w ((mem_fairGoodSet G w).mp hw))))

theorem fair_prob_true {I:Type*} [Fintype I] [DecidableEq I] :
    fairProb (fun _w:I→Bool=>True)=1 := by
  unfold fairProb fairGoodSet
  simp [Fintype.card_bool]

theorem fair_prob_reindex {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e:I≃J)
    (G:(I→Bool)→Prop) :
    fairProb (fun w:J→Bool=>G (w∘e))=fairProb G := by
  classical
  let z := e.arrowCongr (Equiv.refl Bool)
  have he (w:I→Bool) : z w∘e=w := by funext i; simp [z,Equiv.arrowCongr,Function.comp_def]
  have hz (w:J→Bool) : z.symm w = w∘e := by funext i; simp [z,Equiv.arrowCongr,Function.comp_def]
  have eq : (fairGoodSet G).image z=fairGoodSet (fun w:J→Bool=>G (w∘e)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      refine (mem_fairGoodSet (fun w:J→Bool=>G (w∘e)) (z v)).mpr ?_
      change G (z v∘e)
      rw [he]
      exact (mem_fairGoodSet G v).mp hv
    · intro hw
      have H := (mem_fairGoodSet _ _).mp hw
      refine mem_image.mpr ⟨z.symm w,(mem_fairGoodSet _ _).mpr ?_,z.apply_symm_apply w⟩
      rwa [hz]
  unfold fairProb
  rw [←eq,card_image_of_injective _ z.injective,Fintype.card_congr e]

/-- Product of independent events on disjoint complementary label sets. -/
theorem fair_prob_split {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I)
    (G:(↥S→Bool)→Prop) (H:(↥Sᶜ→Bool)→Prop) :
    fairProb (fun w:I→Bool=>G (fun j:↥S=>w j.val) ∧ H (fun j:↥Sᶜ=>w j.val)) =
      fairProb G*fairProb H := by
  classical
  let R := ↥Sᶜ
  let eR : R ≃ {j : I // j ∉ S} :=
    { toFun := fun j=>⟨j.val,mem_compl.mp j.property⟩
      invFun := fun j=>⟨j.val,mem_compl.mpr j.property⟩
      left_inv := fun j=>Subtype.ext rfl
      right_inv := fun j=>Subtype.ext rfl }
  let e : (↥S ⊕ R) ≃ I := (Equiv.sumCongr (Equiv.refl _) eR).trans (Equiv.sumCompl (fun j=>j∈S))
  let z : ((↥S→Bool)×(R→Bool)) ≃ (I→Bool) :=
    (Equiv.sumArrowEquivProdArrow (↥S) R Bool).symm.trans (e.arrowCongr (Equiv.refl Bool))
  have left (x:↥S→Bool) (y:R→Bool) (j:↥S) : z (x,y) j.val=x j := by
    have h : e.symm j.val=Sum.inl j := by
      apply e.injective
      simp [e]
    simp [z,Equiv.arrowCongr,h]
  have right (x:↥S→Bool) (y:R→Bool) (j:R) : z (x,y) j.val=y j := by
    have h : e.symm j.val=Sum.inr j := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    simp [z,Equiv.arrowCongr,h]
  have hcard : Fintype.card I=Fintype.card ↥S+Fintype.card R := by
    rw [←Fintype.card_congr e,Fintype.card_sum]
  let X := fairGoodSet G
  let Y := fairGoodSet H
  let Z := fairGoodSet (fun w:I→Bool=>G (fun j:↥S=>w j.val) ∧ H (fun j:↥Sᶜ=>w j.val))
  have heq : (X×ˢY).image z=Z := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact (mem_fairGoodSet _ _).mpr (by
        rw [show (fun j:↥S=>z (x,y) j.val)=x from funext (left x y),
          show (fun j:↥Sᶜ=>z (x,y) j.val)=y from funext (right x y)]
        exact ⟨(mem_fairGoodSet _ _).mp hx,(mem_fairGoodSet _ _).mp hy⟩)
    · intro hw
      let pair := z.symm w
      have hw' : z pair=w := z.apply_symm_apply w
      obtain ⟨hg,hh⟩ := (mem_fairGoodSet _ _).mp hw
      refine mem_image.mpr ⟨pair,mem_product.mpr ⟨(mem_fairGoodSet _ _).mpr ?_,(mem_fairGoodSet _ _).mpr ?_⟩,hw'⟩
      · have hh : (fun j:↥S=>w j.val)=pair.1 := by
          rw [←hw']
          exact funext (left pair.1 pair.2)
        rwa [←hh]
      · have hh' : (fun j:↥Sᶜ=>w j.val)=pair.2 := by
          rw [←hw']
          exact funext (right pair.1 pair.2)
        rwa [←hh']
  unfold fairProb
  change (Z.card:ℝ)/(2:ℝ)^Fintype.card I = ((X.card:ℝ)/(2:ℝ)^Fintype.card ↥S)*((Y.card:ℝ)/(2:ℝ)^Fintype.card R)
  rw [←heq,card_image_of_injective _ z.injective,card_product,hcard,pow_add,Nat.cast_mul]
  ring

theorem fair_prob_subset_marginal {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I)
    (G:(↥S→Bool)→Prop) :
    fairProb (fun w:I→Bool=>G (fun j:↥S=>w j.val))=fairProb G := by
  have h := fair_prob_split S G (fun _w:↥Sᶜ→Bool=>True)
  simpa [fair_prob_true] using h

/-- Exact signed trace criterion on a common subset of labels. -/
def goodRestricted {I:Type*} [Fintype I] [DecidableEq I] (F:Finset (Finset I))
    (S:Finset I) (B:ℝ) (w:↥S→Bool) : Prop :=
  ∀ T∈F, |∑ i∈(univ:Finset ↥S).filter (fun i=>i.val∈T),signValue (w i)|≤B

/-- Exact signed trace criterion on all labels. -/
def goodTrace {I:Type*} [Fintype I] [DecidableEq I] (F:Finset (Finset I))
    (B:ℝ) (w:I→Bool) : Prop :=
  ∀ T∈F, |∑ i∈T,signValue (w i)|≤B

theorem good_restricted_sum_eq {I:Type*} [Fintype I] [DecidableEq I]
    (T S:Finset I) (w:I→Bool) :
    ∑ i∈(univ:Finset ↥S).filter (fun i=>i.val∈T), signValue (w i.val) =
      ∑ i∈T∩S,signValue (w i) := by
  classical
  let U := (univ:Finset ↥S).filter (fun i=>i.val∈T)
  have im : U.image Subtype.val=T∩S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨(mem_filter.mp hj).2,j.property⟩
    · intro hi
      let j:↥S := ⟨i,(mem_inter.mp hi).2⟩
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).1⟩,rfl⟩
  rw [←im,sum_image Subtype.val_injective.injOn]

theorem restricted_probability_eq_full {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset (Finset I)) (S:Finset I) (B:ℝ) :
    fairProb (goodRestricted F S B)=
      fairProb (fun w:I→Bool=>∀ T∈F, |∑ i∈T∩S,signValue (w i)|≤B) := by
  rw [←fair_prob_subset_marginal S]
  have he (w:I→Bool) :
      goodRestricted F S B (fun j:↥S=>w j.val) ↔
      ∀ T∈F, |∑ i∈T∩S,signValue (w i)|≤B := by
    unfold goodRestricted
    simp_rw [good_restricted_sum_eq]
  apply le_antisymm
  · exact fair_prob_mono (fun w hw=>(he w).mp hw)
  · exact fair_prob_mono (fun w hw=>(he w).mpr hw)

theorem combine_restricted_good {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset (Finset I)) (S:Finset I) (A B:ℝ) :
    fairProb (goodRestricted F S A)*fairProb (goodRestricted F Sᶜ B) ≤
      fairProb (goodTrace F (A+B)) := by
  rw [←fair_prob_split S]
  apply fair_prob_mono
  intro w hw
  intro T hT
  have H1 := hw.1 T hT
  have H2 := hw.2 T hT
  rw [good_restricted_sum_eq] at H1 H2
  have hsum : (∑ i∈T∩S,signValue (w i))+(∑ i∈T∩Sᶜ,signValue (w i)) =
      ∑ i∈T,signValue (w i) := by
    have h0 : T.filter (fun i=>i∈S)=T∩S := by ext i; simp
    have h1 : T.filter (fun i=>¬i∈S)=T∩Sᶜ := by ext i; simp
    rw [←h0,←h1,sum_filter_add_sum_filter_not]
  rw [←hsum]
  exact (abs_add_le _ _).trans (add_le_add H1 H2)

end
end Vale.CompanionSmall
