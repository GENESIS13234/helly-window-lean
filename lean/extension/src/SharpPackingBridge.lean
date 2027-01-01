import SharpPackingAverage
import WeightedUnitGraph
import Mathlib.Data.Fin.Embedding

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

def fiber {N L : ℕ} (F : Finset (Finset (Fin N))) (s : Fin L → Fin N) (T : Finset (Fin L)) :=
  F.filter (fun A => pull s A = T)

def liftTrace {L : ℕ} (i : Fin (L+1)) (T : Finset (Fin L)) : Finset (Fin (L+1)) :=
  T.map i.succAboveEmb

theorem liftTrace_injective {L : ℕ} (i : Fin (L+1)) : Function.Injective (liftTrace i) := by
  intro A B h
  exact map_injective _ h

theorem liftTrace_omits {L : ℕ} (i : Fin (L+1)) (T : Finset (Fin L)) : i ∉ liftTrace i T := by
  intro h
  obtain ⟨k,_,hk⟩ := mem_map.mp h
  exact Fin.succAbove_ne i k hk

theorem liftTrace_mem {L : ℕ} (i : Fin (L+1)) (T : Finset (Fin L)) (j : Fin L) :
    i.succAbove j ∈ liftTrace i T ↔ j∈T := by
  exact Finset.mem_map' (f:=i.succAboveEmb)

theorem pull_insertNth_false {N L : ℕ} (i : Fin (L+1)) (j : Fin N)
    (s : Fin L→Fin N) (A : Finset (Fin N)) (T : Finset (Fin L)) :
    pull (Fin.insertNth i j s) A = liftTrace i T ↔ pull s A=T ∧ j∉A := by
  constructor
  · intro h
    constructor
    · ext k
      have he := Iff.of_eq (congrArg (fun Z : Finset (Fin (L+1)) => i.succAbove k∈Z) h)
      simpa [pull,liftTrace_mem,Fin.insertNth_apply_succAbove] using he
    · have he := Iff.of_eq (congrArg (fun Z : Finset (Fin (L+1)) => i∈Z) h)
      simp only [pull,mem_filter,mem_univ,true_and,Fin.insertNth_apply_same] at he
      exact fun hj=>liftTrace_omits i T (he.mp hj)
  · rintro ⟨rfl,hj⟩
    ext k
    by_cases he : k=i
    · subst k; simp [pull,hj,liftTrace_omits]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
      simp [pull,liftTrace_mem,Fin.insertNth_apply_succAbove]

theorem pull_insertNth_true {N L : ℕ} (i : Fin (L+1)) (j : Fin N)
    (s : Fin L→Fin N) (A : Finset (Fin N)) (T : Finset (Fin L)) :
    pull (Fin.insertNth i j s) A = insert i (liftTrace i T) ↔ pull s A=T ∧ j∈A := by
  constructor
  · intro h
    constructor
    · ext k
      have he := Iff.of_eq (congrArg (fun Z : Finset (Fin (L+1)) => i.succAbove k∈Z) h)
      simpa [pull,liftTrace_mem,Fin.insertNth_apply_succAbove,Fin.succAbove_ne] using he
    · have he := Iff.of_eq (congrArg (fun Z : Finset (Fin (L+1)) => i∈Z) h)
      simpa [pull] using he
  · rintro ⟨rfl,hj⟩
    ext k
    by_cases he : k=i
    · subst k; simp [pull,hj]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
      simp [pull,liftTrace_mem,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]

theorem weight_lift_false {N L : ℕ} (F : Finset (Finset (Fin N))) (i : Fin (L+1))
    (j : Fin N) (s : Fin L→Fin N) (T : Finset (Fin L)) :
    (fiber F (Fin.insertNth i j s) (liftTrace i T)).card =
      splitZero (fiber F s T) j := by
  congr 1
  ext A
  simp [fiber,splitZero,pull_insertNth_false,and_assoc]

theorem weight_lift_true {N L : ℕ} (F : Finset (Finset (Fin N))) (i : Fin (L+1))
    (j : Fin N) (s : Fin L→Fin N) (T : Finset (Fin L)) :
    (fiber F (Fin.insertNth i j s) (insert i (liftTrace i T))).card =
      splitOne (fiber F s T) j := by
  congr 1
  ext A
  simp [fiber,splitOne,pull_insertNth_true,and_assoc]

theorem fiber_card_pos_iff {N L : ℕ} (F : Finset (Finset (Fin N))) (s : Fin L→Fin N)
    (T : Finset (Fin L)) :
    0 < (fiber F s T).card ↔ T ∈ F.image (pull s) := by
  rw [card_pos]
  constructor
  · rintro ⟨A,hA⟩
    exact mem_image.mpr ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2⟩
  · rintro h
    obtain ⟨A,hA,he⟩ := mem_image.mp h
    exact ⟨A,mem_filter.mpr ⟨hA,he⟩⟩

theorem liftTrace_surj_omit {L : ℕ} (i : Fin (L+1)) (Z : Finset (Fin (L+1))) (hi : i∉Z) :
    ∃ T : Finset (Fin L), liftTrace i T=Z := by
  refine ⟨univ.filter (fun k=>i.succAbove k∈Z),?_⟩
  ext k
  by_cases he : k=i
  · subst k; exact iff_of_false (liftTrace_omits i _) hi
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
    simp [liftTrace_mem]

def directionWeight {N L : ℕ} (F : Finset (Finset (Fin N))) (s : Fin L→Fin N) (i : Fin L) : ℕ :=
  ∑ Z ∈ edgeSources (F.image (pull s)) i,
    min (fiber F s Z).card (fiber F s (insert i Z)).card

/-- Exact correspondence between the weighted one-inclusion edges in a
direction and nontrivial splits of the reduced-sample fibers. -/
theorem directionWeight_split {N L : ℕ} (F : Finset (Finset (Fin N)))
    (i : Fin (L+1)) (j : Fin N) (s : Fin L→Fin N) :
    directionWeight F (Fin.insertNth i j s) i =
      ∑ T ∈ F.image (pull s), min (splitZero (fiber F s T) j) (splitOne (fiber F s T) j) := by
  classical
  let G := F.image (pull s)
  let split (T : Finset (Fin L)) := min (splitZero (fiber F s T) j) (splitOne (fiber F s T) j)
  let H := G.filter (fun T=>0<split T)
  let E := edgeSources (F.image (pull (Fin.insertNth i j s))) i
  have memE (T : Finset (Fin L)) : liftTrace i T∈E ↔ 0<split T := by
    change liftTrace i T∈edgeSources _ _ ↔ _
    simp only [edgeSources,mem_filter,liftTrace_omits,true_and,←fiber_card_pos_iff,
      weight_lift_false,weight_lift_true,split,lt_min_iff]
    tauto
  have HG : ∀ T, 0<split T→T∈G := by
    intro T ht
    apply (fiber_card_pos_iff F s T).mp
    have hzero : 0<splitZero (fiber F s T) j := lt_of_lt_of_le ht (min_le_left _ _)
    exact hzero.trans_le (card_filter_le _ _)
  have hE : H.image (liftTrace i)=E := by
    ext Z
    constructor
    · intro hz
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
      exact (memE T).mpr (mem_filter.mp hT).2
    · intro hz
      have ho := (mem_filter.mp hz).2.1
      obtain ⟨T,rfl⟩ := liftTrace_surj_omit i Z ho
      have ht := (memE T).mp hz
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨HG T ht,ht⟩,rfl⟩
  unfold directionWeight
  change ∑ Z∈E,min (fiber F (Fin.insertNth i j s) Z).card (fiber F (Fin.insertNth i j s) (insert i Z)).card = _
  rw [←hE,sum_image]
  · simp only [weight_lift_false, weight_lift_true]
    change ∑ T∈H, split T=∑ T∈G, split T
    apply sum_subset (filter_subset _ _)
    intro T hT ht
    have he : ¬0<split T := fun hp=>ht (mem_filter.mpr ⟨hT,hp⟩)
    omega
  · exact (liftTrace_injective i).injOn

end
end Vale.CompanionPacking
