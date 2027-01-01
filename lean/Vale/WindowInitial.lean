import Vale.Extraction
import Vale.WindowTargets
import Vale.Helly
import Mathlib.Tactic.Linarith

namespace Vale.WindowInitial
open Finset
noncomputable section

/-- A finite set of actual ordered covers represents every possible trace.
The witnesses still cover E, not only the observed labels. -/
theorem finiteRepresentatives {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) {h N : ℕ} (P : Fin N → ↥E) :
    ∃ M : ℕ, ∃ H : Fin M → Fin h → V → Prop,
    ∃ T : Fin M → Fin h → Finset (Fin N),
      (∀ a i, IsWindowCap E (H a i)) ∧
      (∀ a x, x ∈ E → ∃ i, H a i x) ∧
      (∀ a i l, l ∈ T a i ↔ H a i (P l).val) ∧
      ∀ G : Fin h → V → Prop, (∀ i, IsWindowCap E (G i)) →
        (∀ x ∈ E, ∃ i, G i x) →
        ∃ a, ∀ i l, l ∈ T a i ↔ G i (P l).val := by
  classical
  let valid (G : Fin h → V → Prop) :=
    (∀ i, IsWindowCap E (G i)) ∧ (∀ x ∈ E, ∃ i, G i x)
  let trace (G : Fin h → V → Prop) (i : Fin h) :=
    univ.filter (fun l : Fin N => G i (P l).val)
  let Row := {T : Fin h → Finset (Fin N) // ∃ G, valid G ∧ trace G = T}
  let e := (Fintype.equivFin Row).symm
  let H (a : Fin (Fintype.card Row)) := (e a).property.choose
  have hs (a : Fin (Fintype.card Row)) : valid (H a) ∧ trace (H a) = (e a).val :=
    (e a).property.choose_spec
  refine ⟨Fintype.card Row, H, fun a => (e a).val,
    fun a => (hs a).1.1, fun a => (hs a).1.2, ?_, ?_⟩
  · intro a i l
    change l ∈ (e a).val i ↔ _
    rw [← (hs a).2]
    simp [trace]
  · intro G hc hv
    let row : Row := ⟨trace G, ⟨G, ⟨hc,hv⟩,rfl⟩⟩
    refine ⟨e.symm row, ?_⟩
    intro i l
    change l ∈ (e (e.symm row)).val i ↔ _
    rw [e.apply_symm_apply]
    simp [row,trace]

/-- The initial heavy tests and bounded partition. The rows not hit by a
heavy test have coordinate masses at most b+γ; all rows in each fibre share
a genuine inner approximation with loss at most γ. -/
theorem initialGroups {M h N : ℕ}
    (T : Fin M → Fin h → Finset (Fin N)) (b : Fin h → ℝ)
    (γ : ℝ) (hg : 0 < γ)
    (lib : Finset (Finset (Fin N)))
    (approx : ∀ a i, ∃ X ∈ lib, X ⊆ T a i ∧
      ((T a i).card : ℝ) - X.card ≤ γ/2) :
    ∃ tests : Finset (Fin h × Finset (Fin N)),
    ∃ groups : Finset (Fin h → Finset (Fin N)),
    ∃ rows : (Fin h → Finset (Fin N)) → Finset (Fin M),
      tests.card ≤ h * lib.card ∧ groups.card ≤ lib.card ^ h ∧
      (∀ z ∈ tests, b z.1 + γ/2 ≤ (z.2.card : ℝ)) ∧
      (∀ B ∈ groups, ∀ a ∈ rows B, ∀ i,
        B i ⊆ T a i ∧ ((T a i).card : ℝ) ≤ b i + γ ∧
        ((T a i \ B i).card : ℝ) ≤ γ) ∧
      ∀ a, (∃ z ∈ tests, z.2 ⊆ T a z.1) ∨
        ∃ B ∈ groups, a ∈ rows B := by
  classical
  let tests := ((univ : Finset (Fin h)).product lib).filter
    (fun z => b z.1 + γ/2 ≤ (z.2.card : ℝ))
  let tag (a : Fin M) (i : Fin h) := (approx a i).choose
  have tagSpec (a : Fin M) (i : Fin h) := (approx a i).choose_spec
  let allTags := (univ : Finset (Fin h → ↥lib)).image
    (fun B i => (B i).val)
  let live (a : Fin M) := ∀ z ∈ tests, ¬ z.2 ⊆ T a z.1
  let rows (B : Fin h → Finset (Fin N)) := univ.filter
    (fun a : Fin M => live a ∧ tag a = B)
  refine ⟨tests, allTags, rows, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [tests]
    exact (card_filter_le _ _).trans (by rw [card_product,card_univ,Fintype.card_fin])
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  · intro z hz
    exact (mem_filter.mp hz).2
  · intro B hB a ha i
    obtain ⟨hl,he⟩ := (mem_filter.mp ha).2
    have hs := tagSpec a i
    have hi : tag a i = B i := congrFun he i
    have sub : B i ⊆ T a i := hi ▸ hs.2.1
    have hlt : ((B i).card : ℝ) < b i + γ/2 := by
      by_contra! bad
      have mem : (i,B i) ∈ tests := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,hi ▸ hs.1⟩,bad⟩
      exact hl _ mem sub
    have hdiff : ((T a i).card : ℝ) - (B i).card ≤ γ/2 := by
      simpa only [← hi] using hs.2.2
    refine ⟨sub,by linarith,?_⟩
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    linarith
  · intro a
    by_cases hd : ∃ z ∈ tests, z.2 ⊆ T a z.1
    · exact Or.inl hd
    · right
      let B : Fin h → ↥lib := fun i => ⟨tag a i,(tagSpec a i).1⟩
      refine ⟨tag a, mem_image.mpr ⟨B,mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,?_,rfl⟩⟩
      exact fun z hz hs => hd ⟨z,hz,hs⟩

end
end Vale.WindowInitial
