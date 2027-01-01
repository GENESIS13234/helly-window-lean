import RandomPairFinal
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Exactly disintegrate a finite colour word by a specified allocation of
its labels to colour groups, with each group's own number of colours.
In particular a size-two group has independent fair binary words and an
odd singleton group has exactly one local word. -/
def allocatedWordEquiv {I C J:Type*} (a:I→J) (g:C→J) :
    {w:I→C // ∀ i,g (w i)=a i} ≃
      ((j:J)→{i:I//a i=j}→{c:C//g c=j}) where
  toFun w j i := ⟨w.val i.val,(w.prop i.val).trans i.prop⟩
  invFun u := ⟨fun i=>(u (a i) ⟨i,rfl⟩).val,fun i=>(u (a i) ⟨i,rfl⟩).prop⟩
  left_inv w := by ext i;rfl
  right_inv u := by
    funext j i
    obtain ⟨i,hi⟩:=i
    subst j
    rfl

/-- Cardinality of the exact allocation fiber. The distribution of the
color word restricted to that fiber is uniform on the product of the
local color word spaces. -/
theorem allocated_word_count {I C J:Type*} [Fintype I] [DecidableEq I] [Fintype C]
    [Fintype J] [DecidableEq J] (a:I→J) (g:C→J) :
    Fintype.card {w:I→C // ∀ i,g (w i)=a i} =
      ∏ j:J,(Fintype.card {c:C//g c=j})^(Fintype.card {i:I//a i=j}) := by
  rw [Fintype.card_congr (allocatedWordEquiv a g),Fintype.card_pi]
  simp only [Fintype.card_fun]

/-- Any retained global event contained in a product of local events has
cardinality at most the exact product of local counts. No probabilistic
independence premise is assumed. -/
theorem allocated_event_count_le {I C J:Type*} [Fintype I] [DecidableEq I] [Fintype C]
    [Fintype J] [DecidableEq J] (a:I→J) (g:C→J)
    (G:Finset {w:I→C // ∀ i,g (w i)=a i})
    (B:(j:J)→Finset ({i:I//a i=j}→{c:C//g c=j}))
    (h:∀ w∈G,∀ j,allocatedWordEquiv a g w j∈B j) :
    G.card≤∏ j,(B j).card := by
  let e:=allocatedWordEquiv a g
  have hmap : Function.Injective (fun w:G=>
    fun j=> (⟨e w.val j,h w.val w.prop j⟩:B j)) := by
    intro u v huv
    apply Subtype.ext
    apply e.injective
    funext j
    exact congrArg Subtype.val (congrFun huv j)
  have h' := Fintype.card_le_of_injective _ hmap
  rw [Fintype.card_pi,Fintype.card_coe] at h'
  simpa only [Fintype.card_coe] using h'
end
end Vale.CompanionSmall
