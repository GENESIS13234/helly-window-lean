import SharpPackingFinal
import PackingMetric
import CompanionTargets
import Mathlib.Tactic.FieldSimp
namespace Vale.CompanionSmall
open Finset
open Vale.CompanionPacking
noncomputable section

def indicator {n:ℕ} (T:Finset (Fin n)) (i:Fin n) : ℝ := if i∈T then 1 else 0

theorem indicator_difference_norm {n:ℕ} (A B:Finset (Fin n)) :
    ∑ i,(indicator A i-indicator B i)^2 = (separation A B).card := by
  classical
  have he (i:Fin n) : (indicator A i-indicator B i)^2 =
      if i∈separation A B then (1:ℝ) else 0 := by
    by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [indicator,separation,ha,hb] <;> norm_num
  simp_rw [he]
  rw [sum_boole]
  simp

/-- Actual strict-halfspace nested parent maps with base-16 scales.
Each parent is fixed once per node (not once per terminal path).
This is the sharp exponent d, with no product of neighboring net sizes. -/
theorem sharp_net_chain {d n:ℕ} (P:Fin n→Vale.Companion.Point d) (hn:0<n) :
    let F := halfspaceFamily P
    let C : ℝ := 4*((d:ℝ)+1)*(4*((d:ℝ)+1)+2)^d
    ∃ G : ℕ→Finset (Finset (Fin n)), ∃ parent:ℕ→Finset (Fin n)→Finset (Fin n),
      G 0={∅} ∧
      (∀ i,G i⊆F) ∧
      (∀ i,(G i).card≤C*(16:ℝ)^(d*i)) ∧
      (∀ i T,T∈G (i+1) → parent i T∈G i ∧
        (separation T (parent i T)).card≤(n:ℝ)/(16:ℝ)^i) ∧
      ∀ L, (n:ℝ)/(16:ℝ)^L<1 → F⊆G L := by
  classical
  let F := halfspaceFamily P
  let C : ℝ := 4*((d:ℝ)+1)*(4*((d:ℝ)+1)+2)^d
  have hC : 1≤C := by
    dsimp [C]
    have h1 : 1≤(4*((d:ℝ)+1)+2)^d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d])
    have h2 : (1:ℝ)≤4*((d:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    exact one_le_mul_of_one_le_of_one_le h2 h1
  have hemp : ∅∈F := by
    apply (mem_halfspaceFamily P ∅).mpr
    refine ⟨0,1,?_⟩
    simp
  have hrep (i:ℕ) : ∃ G:Finset (Finset (Fin n)),
      (i=0 → G={∅}) ∧ G⊆F ∧
      (G.card:ℝ)≤C*(16:ℝ)^(d*i) ∧
      ∀ T∈F,∃ B∈G,(separation T B).card≤(n:ℝ)/(16:ℝ)^i := by
    by_cases hi:i=0
    · subst i
      refine ⟨{∅},by simp,singleton_subset_iff.mpr hemp,by simpa using hC,?_⟩
      intro T _
      refine ⟨∅,mem_singleton_self _,?_⟩
      have h : (separation T ∅).card≤n := by
        exact (card_le_univ _).trans (by simp)
      simpa using (Nat.cast_le (α:=ℝ)).mpr h
    · let δ : ℝ := 1/(16:ℝ)^i
      have hd0 : 0<δ := by dsimp [δ]; positivity
      have hd1 : δ≤1 := by
        dsimp [δ]
        exact (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<16) i)).mpr (by simpa using (one_le_pow₀ (by norm_num : (1:ℝ)≤16) : 1≤(16:ℝ)^i))
      obtain ⟨G,hsub,hcard,hcov⟩ := halfspace_optimal_exponent_net P δ hn hd0 hd1
      have hdim : Module.finrank ℝ (Vale.Companion.Point d)=d := by simp [Vale.Companion.Point]
      rw [hdim] at hcard
      refine ⟨G,fun h=>False.elim (hi h),hsub,?_,?_⟩
      · apply hcard.trans_eq
        dsimp [C,δ]
        rw [div_div_eq_mul_div,div_one,mul_pow,pow_mul]
        push_cast
        ring
      · intro T hT
        obtain ⟨B,hB,h⟩ := hcov T hT
        refine ⟨B,hB,?_⟩
        dsimp [δ] at h
        simpa only [one_div,inv_mul_eq_div] using h
  choose G hG0 hGsub hGcard hGcov using hrep
  let parent (i:ℕ) (T:Finset (Fin n)) : Finset (Fin n) :=
    if h:T∈F then (hGcov i T h).choose else ∅
  refine ⟨G,parent,hG0 0 rfl,hGsub,hGcard,?_,?_⟩
  · intro i T hT
    have h := hGsub (i+1) hT
    dsimp only [parent]
    rw [dif_pos h]
    exact (hGcov i T h).choose_spec
  · intro L hL T hT
    obtain ⟨B,hB,hd⟩ := hGcov L T hT
    have h := representative_exact T B (1/(16:ℝ)^L)
      (by simpa only [one_div,inv_mul_eq_div] using hd)
      (by simpa only [one_div,inv_mul_eq_div] using hL)
    rwa [h]

end
end Vale.CompanionSmall
