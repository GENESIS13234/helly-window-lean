import CompanionThinningBasics
import CompanionPilot
import Packing
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators
/-- Coordinatewise swap of two independent uniform words, selected by
a fixed fair-bit word. This involution preserves the exact uniform law. -/
def swapPairWord {n b : ℕ} (e : Fin n → Fin 2) :
    (Fin n → Fin b×Fin b) ≃ (Fin n → Fin b×Fin b) where
  toFun p j := if e j=0 then p j else (p j).swap
  invFun p j := if e j=0 then p j else (p j).swap
  left_inv p := by
    funext j
    by_cases h : e j=0 <;> simp [h]
  right_inv p := by
    funext j
    by_cases h : e j=0 <;> simp [h]

theorem pairedAvg_swap {n b : ℕ} (e : Fin n → Fin 2)
    (F : (Fin n → Fin b×Fin b) → ℝ) :
    pairedAvg (fun p => F (swapPairWord e p)) = pairedAvg F := by
  unfold pairedAvg
  rw [(swapPairWord e).sum_comp F]

/-- Extra independent fair flips may be introduced before measuring any
event of two iid words. Fubini is just commuting the finite sums. -/
theorem pairedAvg_random_swap {n b : ℕ} (F : (Fin n → Fin b×Fin b) → ℝ) :
    pairedAvg F = pairedAvg (fun p => avg (fun e : Fin n → Fin 2 => F (swapPairWord e p))) := by
  calc
    _ = avg (fun _e : Fin n → Fin 2 => pairedAvg F) := (thin_avg_const (by norm_num) _).symm
    _ = avg (fun e : Fin n → Fin 2 => pairedAvg (fun p => F (swapPairWord e p))) := by
      congr 1; funext e
      exact (pairedAvg_swap e F).symm
    _ = _ := by
      unfold avg pairedAvg
      simp only [div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
      ring

/-- Conditional on the original pair, normalize the random swaps so
bit zero always means the positive sign on disagreement labels. -/
def alignedFlipWord {n b : ℕ} (k : ℕ) (p : Fin n → Fin b×Fin b) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun e j := if (p j).1.val<k then e j else Equiv.swap 0 1 (e j)
  invFun e j := if (p j).1.val<k then e j else Equiv.swap 0 1 (e j)
  left_inv e := by
    funext j
    by_cases h : (p j).1.val<k <;> simp [h]
  right_inv e := by
    funext j
    by_cases h : (p j).1.val<k <;> simp [h]

theorem avg_align {n b : ℕ} (k : ℕ) (p : Fin n → Fin b×Fin b)
    (F : (Fin n → Fin 2) → ℝ) :
    avg (fun e => F (alignedFlipWord k p e)) = avg F := by
  unfold avg
  rw [(alignedFlipWord k p).sum_comp F]

/-- Partitioning the label set of a uniform iid word into A and its
complement is an exact product equivalence. -/
def restrictWordEquiv {n b : ℕ} (A : Finset (Fin n)) :
    (Fin n → Fin b) ≃ ((↥A → Fin b)×(pilotComplement A → Fin b)) where
  toFun e := (fun j => e j.val,fun j => e j.val)
  invFun f j := if h : j∈A then f.1 ⟨j,h⟩ else f.2 ⟨j,h⟩
  left_inv e := by
    funext j; by_cases h : j∈A <;> simp [h]
  right_inv f := by
    apply Prod.ext
    · funext j; simp [j.property]
    · funext j; simp [j.property]

theorem avg_restrict_word {n b : ℕ} (A : Finset (Fin n)) (bp : 0 < b)
    (G : (↥A → Fin b) → ℝ) :
    avg (fun w : Fin n → Fin b => G (fun j => w j.val)) = onPilotAvg G := by
  classical
  have br : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  unfold avg onPilotAvg
  have eq : (∑ w : Fin n → Fin b,G (fun j => w j.val)) =
      ∑ f : (↥A → Fin b)×(pilotComplement A → Fin b),G f.1 :=
    (restrictWordEquiv A).sum_comp (fun f => G f.1)
  rw [eq,Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,card_univ,Fintype.card_fun,Fintype.card_fin]
  have comp : Fintype.card (pilotComplement A)=n-A.card := by
    change Fintype.card {j : Fin n // j ∉ A}=n-A.card
    rw [Fintype.card_subtype_compl]
    simp
  rw [comp,Nat.cast_pow]
  have ac : A.card≤n := by simpa using A.card_le_univ
  have bn : (b:ℝ)^n=(b:ℝ)^A.card*(b:ℝ)^(n-A.card) := by rw [← pow_add,Nat.add_sub_of_le ac]
  rw [bn]
  field_simp

theorem selectedCount_sum {n b : ℕ} (H : Finset (Fin n)) (k : ℕ) (w : Fin n → Fin b) :
    (selectedCount H k w:ℝ) = ∑ j∈H, if (w j).val<k then (1:ℝ) else 0 := by
  classical
  rw [← sum_filter]
  simp [selectedCount]

/-- Under a swap, the difference process is exactly a fair sign sum on
the disagreement support, after reindexing signs. -/
theorem pairedDifference_swap_eq {n b : ℕ} (k : ℕ) (p : Fin n → Fin b×Fin b)
    (e : Fin n → Fin 2) (H : Finset (Fin n)) :
    let A := disagreementSupport k p
    pairedDifference H k (swapPairWord e p) =
      2*((pilotHits A H (fun j => alignedFlipWord k p e j.val) (by norm_num):ℝ)-
        (pilotTrace A H).card/2) := by
  classical
  let A := disagreementSupport k p
  let z := alignedFlipWord k p e
  let g (j : Fin n) : ℝ :=
    (if ((swapPairWord e p j).1).val<k then 1 else 0)-
    (if ((swapPairWord e p j).2).val<k then 1 else 0)
  have localEq (j : Fin n) : g j = if j∈A then 2*(if z j=0 then 1 else 0)-1 else 0 := by
    have e2 : e j=0 ∨ e j=1 := by
      have h := (e j).isLt
      by_cases h0 : (e j).val=0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by omega))
    rcases e2 with he|he <;> by_cases hp1 : (p j).1.val<k <;> by_cases hp2 : (p j).2.val<k <;>
      simp [g,A,disagreementSupport,z,alignedFlipWord,swapPairWord,hp1,hp2,he,Equiv.swap_apply_def] <;> norm_num
  have lab : ((pilotTrace A H).filter (fun j =>
       z j.val=⟨0,by norm_num⟩)).image Subtype.val =
      (H∩A).filter (fun j => z j=0) := by
    ext j
    simp only [mem_image,mem_filter,pilotTrace,mem_univ,true_and,mem_inter]
    constructor
    · rintro ⟨a,⟨ha,hz⟩,rfl⟩
      exact ⟨⟨ha,a.property⟩,hz⟩
    · rintro ⟨⟨hH,hA⟩,hz⟩
      exact ⟨⟨j,hA⟩,⟨hH,hz⟩,rfl⟩
  have hitsEq : pilotHits A H (fun j => z j.val) (by norm_num) =
      ((H∩A).filter (fun j=>z j=0)).card := by
    unfold pilotHits
    rw [← lab,card_image_of_injective _ Subtype.val_injective]
  change pairedDifference H k (swapPairWord e p) =
      2*((pilotHits A H (fun j => z j.val) (by norm_num):ℝ)-(pilotTrace A H).card/2)
  rw [pilotTrace_card,hitsEq]
  unfold pairedDifference
  simp_rw [selectedCount_sum]
  rw [← sum_sub_distrib]
  change ∑ j∈H,g j = _
  simp_rw [localEq]
  rw [← sum_filter,show H.filter (fun j=>j∈A)=H∩A by ext j; simp]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have Hsum : (∑ j∈H∩A, if z j=0 then (1:ℝ) else 0) =
      (((H∩A).filter (fun j=>z j=0)).card:ℝ) := by
    rw [← sum_filter]; simp
  rw [Hsum,inter_comm A H]
  ring

noncomputable def restrictedTraces {n : ℕ} (A : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (e : ↥A ≃ Fin A.card) : Finset (Finset (Fin A.card)) :=
  F.image (fun H => (pilotTrace A H).map e.toEmbedding)

/-- Restriction to any subset of labels preserves the given trace
growth inequality. Repeated sample labels remain allowed. -/
theorem restrictedGrowth {n : ℕ} (A : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (e : ↥A ≃ Fin A.card)
    (C : ℝ) (v : ℕ) (growth : PolynomialGrowth F C v) :
    PolynomialGrowth (restrictedTraces A F e) C v := by
  classical
  intro L s
  have eq : ((restrictedTraces A F e).image (pull s)) =
      F.image (pull (fun j => (e.symm (s j)).val)) := by
    unfold restrictedTraces
    rw [image_image]
    congr 1
    funext H
    ext j
    simp only [Function.comp_apply,pull,mem_filter,mem_univ,true_and,mem_map,
      Equiv.toEmbedding_apply,pilotTrace]
    constructor
    · rintro ⟨a,ha,he⟩
      have eq : a=e.symm (s j) := by simpa using congrArg e.symm he
      rw [← eq]
      exact ha
    · intro h
      exact ⟨e.symm (s j),h,e.apply_symm_apply _⟩
  rw [eq]
  exact growth L _

end Vale.CompanionUpper
