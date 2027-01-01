import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Orient each unit-distance edge from its endpoint missing the coordinate. -/
def edgeSources (F : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  F.filter (fun A => a ∉ A ∧ insert a A ∈ F)

def unitEdges (F : Finset (Finset α)) : ℕ := ∑ a, (edgeSources F a).card

theorem edgeSources_mono {F G : Finset (Finset α)} (h : F ⊆ G) (a : α) :
    edgeSources F a ⊆ edgeSources G a := by
  intro A hA
  obtain ⟨hm,ha,hi⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨h hm,ha,h hi⟩

theorem edgeSources_inter (F G : Finset (Finset α)) (a : α) :
    edgeSources (F ∩ G) a = edgeSources F a ∩ edgeSources G a := by
  ext A
  simp [edgeSources]
  tauto

theorem edgeSources_union_le (F G : Finset (Finset α)) (a : α) :
    (edgeSources F a).card + (edgeSources G a).card ≤
      (edgeSources (F ∪ G) a).card + (edgeSources (F ∩ G) a).card := by
  have hsub : edgeSources F a ∪ edgeSources G a ⊆ edgeSources (F ∪ G) a :=
    union_subset (edgeSources_mono subset_union_left a) (edgeSources_mono subset_union_right a)
  rw [edgeSources_inter, ←card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card hsub) _

theorem unitEdges_union_le (F G : Finset (Finset α)) :
    unitEdges F + unitEdges G ≤ unitEdges (F ∪ G) + unitEdges (F ∩ G) := by
  unfold unitEdges
  rw [←sum_add_distrib, ←sum_add_distrib]
  exact sum_le_sum fun a _ => edgeSources_union_le F G a

/-- Layer families in the coordinate deletion induction. Every trace in either
layer omits coordinate a; one layer comes from original traces containing it. -/
def layerZero (F : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  F.filter (fun A => a ∉ A)

def layerOne (F : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  (F.filter (fun A => a ∈ A)).image (fun A => A.erase a)

theorem mem_layerZero (F : Finset (Finset α)) (a : α) (A : Finset α) :
    A ∈ layerZero F a ↔ A ∈ F ∧ a ∉ A := by simp [layerZero]

theorem mem_layerOne (F : Finset (Finset α)) (a : α) (A : Finset α) :
    A ∈ layerOne F a ↔ insert a A ∈ F ∧ a ∉ A := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact ⟨by rw [insert_erase (mem_filter.mp hB).2]; exact (mem_filter.mp hB).1,notMem_erase _ _⟩
  · rintro ⟨hF,ha⟩
    exact mem_image.mpr ⟨insert a A, mem_filter.mpr ⟨hF,mem_insert_self _ _⟩,
      erase_insert ha⟩

theorem layers_card (F : Finset (Finset α)) (a : α) :
    (layerZero F a).card+(layerOne F a).card=F.card := by
  have hc : (layerOne F a).card=(F.filter (fun A => a∈A)).card := by
    apply card_image_of_injOn
    intro A hA B hB he
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    change A.erase a = B.erase a at he
    rw [←insert_erase ha, ←insert_erase hb, he]
  rw [hc, Nat.add_comm]
  exact card_filter_add_card_filter_not _

theorem cross_edges (F : Finset (Finset α)) (a : α) :
    edgeSources F a = layerZero F a ∩ layerOne F a := by
  ext A
  simp [edgeSources,mem_layerZero,mem_layerOne]
  tauto

theorem layer_no_edges (F : Finset (Finset α)) (a : α) :
    edgeSources (layerZero F a) a = ∅ ∧ edgeSources (layerOne F a) a = ∅ := by
  constructor <;> ext A <;> simp [edgeSources, mem_layerZero,mem_layerOne]

/-- Partition each direction b ≠ a between the two layers. -/
theorem other_edges (F : Finset (Finset α)) (a b : α) (hne : b ≠ a) :
    (edgeSources F b).card = (edgeSources (layerZero F a) b).card+
      (edgeSources (layerOne F a) b).card := by
  classical
  let Z := (edgeSources F b).filter (fun A => a ∉ A)
  let O := (edgeSources F b).filter (fun A => a ∈ A)
  have hZ : Z = edgeSources (layerZero F a) b := by
    ext A
    simp [Z,edgeSources,mem_layerZero,Ne.symm hne,hne]
    tauto
  have hO : O.image (fun A => A.erase a) = edgeSources (layerOne F a) b := by
    ext A
    constructor
    · intro hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      have hs := mem_filter.mp hB
      have hm := mem_filter.mp hs.1
      have hnot : b ∉ B.erase a := fun h => hm.2.1 ((mem_erase.mp h).2)
      refine mem_filter.mpr ⟨?_,hnot,?_⟩
      · apply (mem_layerOne F a _).mpr
        rw [insert_erase hs.2]
        exact ⟨hm.1,notMem_erase _ _⟩
      · apply (mem_layerOne F a _).mpr
        refine ⟨?_,by simp [Ne.symm hne]⟩
        rw [insert_comm,insert_erase hs.2]
        exact hm.2.2
    · intro hA
      have ha := mem_filter.mp hA
      have h1 := (mem_layerOne F a _).mp ha.1
      have h2 := (mem_layerOne F a _).mp ha.2.2
      refine mem_image.mpr ⟨insert a A, mem_filter.mpr ⟨?_,mem_insert_self _ _⟩,
        erase_insert h1.2⟩
      refine mem_filter.mpr ⟨h1.1,?_,?_⟩
      · simp [hne,ha.2.1]
      · rw [insert_comm]
        exact h2.1
  have hc : (O.image (fun A => A.erase a)).card = O.card := by
    apply card_image_of_injOn
    intro A hA B hB h
    change A.erase a = B.erase a at h
    rw [←insert_erase (mem_filter.mp hA).2, ←insert_erase (mem_filter.mp hB).2,h]
  rw [←hZ,←hO,hc]
  symm
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not _

theorem unitEdges_layers (F : Finset (Finset α)) (a : α) :
    unitEdges F = unitEdges (layerZero F a) + unitEdges (layerOne F a) +
      (layerZero F a ∩ layerOne F a).card := by
  classical
  have ha := layer_no_edges F a
  unfold unitEdges
  rw [←sum_add_distrib]
  rw [←sum_erase_add _ _ (mem_univ a),←sum_erase_add _ _ (mem_univ a)]
  rw [cross_edges,ha.1,ha.2]
  simp only [card_empty, add_zero]
  congr 1
  apply sum_congr rfl
  intro b hb
  exact other_edges F a b (mem_erase.mp hb).1

/-- Projection union cannot increase VC dimension; intersection loses one
because either choice of deleted coordinate is realizable. -/
theorem layers_vc (F : Finset (Finset α)) (a : α) (v : ℕ) (hv : F.vcDim ≤ v) :
    (layerZero F a ∪ layerOne F a).vcDim ≤ v ∧
      ((layerZero F a ∩ layerOne F a).Nonempty →
        0 < v ∧ (layerZero F a ∩ layerOne F a).vcDim ≤ v-1) := by
  classical
  let U := layerZero F a ∪ layerOne F a
  let I := layerZero F a ∩ layerOne F a
  have absent (A : Finset α) (hA : A ∈ U) : a ∉ A := by
    rcases mem_union.mp hA with hz|ho
    · exact (mem_layerZero F a A).mp hz |>.2
    · exact (mem_layerOne F a A).mp ho |>.2
  have no_anchor {S : Finset α} (hs : U.Shatters S) : a ∉ S := by
    intro ha
    obtain ⟨A,hA,hI⟩ := hs (singleton_subset_iff.mpr ha)
    have hm : a ∈ S∩A := by rw [hI]; simp
    exact absent A hA (mem_inter.mp hm).2
  have uvc : U.vcDim ≤ v := by
    apply Finset.sup_le
    intro S hs
    have sh := mem_shatterer.mp hs
    have ha := no_anchor sh
    have orig : F.Shatters S := by
      intro T hT
      obtain ⟨A,hA,hI⟩ := sh hT
      rcases mem_union.mp hA with hz|ho
      · exact ⟨A,(mem_layerZero F a A).mp hz |>.1,hI⟩
      · refine ⟨insert a A,(mem_layerOne F a A).mp ho |>.1,?_⟩
        ext x
        have h := Iff.of_eq (congrArg (fun Z : Finset α => x∈Z) hI)
        simp only [mem_inter,mem_insert] at h ⊢
        by_cases he : x=a
        · subst x; have hn : a∉T := fun ht=>ha (hT ht); simp [ha,hn]
        · tauto
    exact orig.card_le_vcDim.trans hv
  have ivc (S : Finset α) (hS : I.Shatters S) : S.card+1 ≤ v := by
    have sU : U.Shatters S := hS.mono_left inter_subset_union
    have ha := no_anchor sU
    have sh : F.Shatters (insert a S) := by
      intro T hT
      obtain ⟨A,hA,hI⟩ := hS (inter_subset_left : S∩T⊆S)
      have hz := (mem_layerZero F a A).mp (mem_inter.mp hA).1
      have ho := (mem_layerOne F a A).mp (mem_inter.mp hA).2
      by_cases ht : a∈T
      · refine ⟨insert a A,ho.1,?_⟩
        ext x
        have h := Iff.of_eq (congrArg (fun Z : Finset α => x∈Z) hI)
        have hin (hx : x∈T) := mem_insert.mp (hT hx)
        simp only [mem_inter,mem_insert] at h ⊢
        by_cases he : x=a
        · subst x; simp [ht]
        · tauto
      · refine ⟨A,hz.1,?_⟩
        ext x
        have h := Iff.of_eq (congrArg (fun Z : Finset α => x∈Z) hI)
        have hin (hx : x∈T) := mem_insert.mp (hT hx)
        simp only [mem_inter,mem_insert] at h ⊢
        by_cases he : x=a
        · subst x; simp [ht,hz.2]
        · tauto
    have h := sh.card_le_vcDim.trans hv
    rw [card_insert_of_notMem ha] at h
    exact h
  refine ⟨uvc,fun hi => ⟨?_,?_⟩⟩
  · have h := ivc ∅ (shatters_empty.mpr hi)
    simp at h
    omega
  · apply Finset.sup_le
    intro S hs
    have h := ivc S (mem_shatterer.mp hs)
    omega


theorem unitEdges_empty {F : Finset (Finset α)} (h : F = ∅) : unitEdges F=0 := by
  simp [h,unitEdges,edgeSources]

/-- Unweighted one-inclusion bound via coordinate-layer induction. -/
theorem unitEdges_bound_on (S : Finset α) (F : Finset (Finset α)) (v : ℕ)
    (sub : ∀ A∈F, A⊆S) (hv : F.vcDim≤v) :
    unitEdges F ≤ v*F.card := by
  classical
  induction S using Finset.induction_on generalizing F v with
  | empty =>
    have he (a : α) : edgeSources F a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      have h := sub _ (mem_filter.mp ha).2.2 (mem_insert_self a A)
      exact notMem_empty a h
    rw [unitEdges]
    simp [he]
  | @insert a S ha ih =>
    let Z := layerZero F a
    let O := layerOne F a
    let U := Z ∪ O
    let I := Z ∩ O
    have sz : ∀ A∈Z, A⊆S := by
      intro A hA x hx
      have he := (mem_layerZero F a A).mp hA
      rcases mem_insert.mp (sub A he.1 hx) with h | h
      · exact False.elim (he.2 (h ▸ hx))
      · exact h
    have so : ∀ A∈O, A⊆S := by
      intro A hA x hx
      have he := (mem_layerOne F a A).mp hA
      rcases mem_insert.mp (sub _ he.1 (mem_insert_of_mem hx)) with h | h
      · exact False.elim (he.2 (h ▸ hx))
      · exact h
    have su : ∀ A∈U,A⊆S := by
      intro A hA
      rcases mem_union.mp hA with hz|ho
      · exact sz A hz
      · exact so A ho
    have si : ∀ A∈I,A⊆S := fun A hA=>sz A (mem_inter.mp hA).1
    obtain ⟨hu,hi⟩ := layers_vc F a v hv
    have bu := ih U v su hu
    have hc : U.card+I.card=F.card := by
      dsimp [U,I]
      rw [card_union_add_card_inter]
      exact layers_card F a
    have he : unitEdges F ≤ unitEdges U+unitEdges I+I.card := by
      rw [unitEdges_layers F a]
      exact Nat.add_le_add_right (unitEdges_union_le Z O) _
    by_cases hIn : I.Nonempty
    · obtain ⟨hvpos,hI⟩ := hi hIn
      have bi := ih I (v-1) si hI
      calc
        _ ≤ v*U.card+(v-1)*I.card+I.card := he.trans (Nat.add_le_add_right (Nat.add_le_add bu bi) _)
        _ = v*F.card := by
          rw [←hc, Nat.mul_add, Nat.add_assoc, ←Nat.succ_mul]
          have eq : (v-1).succ = v := by omega
          rw [eq]
    · have hzero := not_nonempty_iff_eq_empty.mp hIn
      have hc0 : I.card=0 := by simp [hzero]
      have hE0 := unitEdges_empty hzero
      rw [hE0,hc0,add_zero,add_zero] at he
      rw [hc0,add_zero] at hc
      exact he.trans (by simpa [hc] using bu)

theorem unitEdges_bound (F : Finset (Finset α)) (v : ℕ) (hv : F.vcDim≤v) :
    unitEdges F ≤ v*F.card :=
  unitEdges_bound_on univ F v (fun _ _=>subset_univ _) hv

end
end Vale.CompanionPacking
