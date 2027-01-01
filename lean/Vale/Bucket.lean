import Vale.Helly
import Vale.Prune
import Vale.Extraction

namespace Vale
open Finset

/-- Exhaust a scale by deleting whole nodes. The choice of the surviving
nodes is common to all tuples and the union of the tests is fixed. -/
theorem pruneBucket {A Z : Type*} {M k c : ℕ}
    (node : Fin M → A → Prop) (heavy : Z → Prop) (hit : A → Z → Prop)
    (step : ∀ S : Finset (Fin M), k < S.card →
      ∃ a ∈ S, ∃ T : Finset Z, T.card ≤ c ∧ (∀ z ∈ T, heavy z) ∧
        ∀ x, node a x → ∃ z ∈ T, hit x z)
    (S : Finset (Fin M)) :
    ∃ survivors : Finset (Fin M), ∃ T : Finset Z, survivors ⊆ S ∧
      survivors.card ≤ k ∧ T.card ≤ (S.card - survivors.card) * c ∧
      (∀ z ∈ T, heavy z) ∧
      ∀ a ∈ S, a ∉ survivors → ∀ x, node a x → ∃ z ∈ T, hit x z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases enough : S.card ≤ k
    · exact ⟨S,∅,Subset.rfl,enough,by simp,by simp,fun _ ha hn => (hn ha).elim⟩
    obtain ⟨a,ha,D,hd,hv,hx⟩ := step S (lt_of_not_ge enough)
    obtain ⟨R,T,hsub,hk,ht,hv',hx'⟩ := ih (S.erase a) (erase_ssubset ha)
    have hs := card_le_card hsub
    have eq : S.card - R.card = 1 + ((S.erase a).card - R.card) := by
      have e := card_erase_add_one ha
      omega
    refine ⟨R,D ∪ T,hsub.trans (erase_subset _ _),hk,?_,?_,?_⟩
    · rw [eq, Nat.add_mul, one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hd ht)
    · intro z hz
      exact (mem_union.mp hz).elim (hv z) (hv' z)
    · intro b hb hn x h
      by_cases same : b = a
      · subst b
        obtain ⟨z,hz,hitZ⟩ := hx x h
        exact ⟨z,mem_union_left _ hz,hitZ⟩
      · obtain ⟨z,hz,hitZ⟩ := hx' b (mem_erase.mpr ⟨same,hb⟩) hn x h
        exact ⟨z,mem_union_right _ hz,hitZ⟩

/-- A whole bucket after the initial grouping. We derive transversal
extraction from the actual Helly definition. Only the explicit mass,
approximation and separation conditions are needed from the construction.
There is one fixed list of tests for all removed nodes. -/
theorem hellyBucket {V α : Type*} [Finite α] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N M C : ℕ} (E : Set V) (H : α → Fin (n+1) → V → Prop)
    (hd : Module.finrank ℝ V < n+1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (T : α → Fin (n+1) → Finset (Fin N)) (trace : ∀ a j x, x ∈ T a j ↔ H a j (P x))
    (size : (n+1)*n^n+(n+1) ≤ L)
    (B : Fin M → Fin (n+1) → Finset (Fin N)) (node : Fin M → α → Prop)
    (b : Fin (n+1) → ℝ) (W : ℝ) (hW : 0 ≤ W) (total : ∑ j, b j = (N : ℝ))
    (disj : ∀ a i j, i ≠ j → Disjoint (B a i) (B a j))
    (low : ∀ a j, b j - W ≤ ((B a j).card : ℝ))
    (sub : ∀ a t, node a t → ∀ j, B a j ⊆ T t j)
    (R : ℝ) (sep : 2 * ((n : ℝ)+1) * (n*W) + 4 * (4 * ((n : ℝ)+1) * W) ≤ R)
    (far : ∀ a d, a ≠ d → ∃ j, 2 * R < ((B a j \ B d j).card : ℝ)
        + ((B d j \ B a j).card : ℝ))
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧ 2 * ((n : ℝ)+1) * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card)
    (hne : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1))
    (B₀ : Fin (n+1) → Finset (Fin N)) (γ : ℝ) (nonneg : 0 ≤ γ)
    (margin : ∀ j, (2 * (n : ℝ) + 1) * γ < b j)
    (upper : ∀ a j, ((T a j).card : ℝ) ≤ b j + γ)
    (inner : ∀ a j, B₀ j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B₀ j).card : ℝ) ≤ γ) :
    ∃ survivors : Finset (Fin M), ∃ tests : Finset (Fin (n+1) × Finset (Fin N)),
      survivors.card ≤ L^(n+1) ∧
      tests.card ≤ (M - survivors.card) * (L^(n+1) * ((n+1)*C)) ∧
      (∀ z ∈ tests, b z.1 + W ≤ (z.2.card : ℝ)) ∧
      ∀ a, a ∉ survivors → ∀ t, node a t → ∃ z ∈ tests, z.2 ⊆ T t z.1 := by
  classical
  let heavy (z : Fin (n+1) × Finset (Fin N)) := b z.1 + W ≤ (z.2.card : ℝ)
  let hit (t : α) (z : Fin (n+1) × Finset (Fin N)) := z.2 ⊆ T t z.1
  have extH := extractTransversal E hne H P positions T trace B₀ b γ nonneg total
    margin upper inner loss (smallSubcover E H affine helly)
  have step (S : Finset (Fin M)) (hs : L^(n+1) < S.card) :
      ∃ a ∈ S, ∃ D : Finset (Fin (n+1) × Finset (Fin N)), D.card ≤ L^(n+1) * ((n+1)*C) ∧
        (∀ z ∈ D, heavy z) ∧ ∀ x, node a x → ∃ z ∈ D, hit x z := by
    let e := (Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)).symm
    let idx (a : Fin S.card) := (e a).val
    have inj : Function.Injective idx := fun _ _ h => e.injective (Subtype.ext h)
    obtain ⟨a,D,num,mass,det⟩ := eliminateNode E H hd affine rows extH P positions T trace
      size hs (fun x => B (idx x)) (fun x => node (idx x)) b W hW total
      (fun x => disj (idx x)) (fun x => low (idx x)) (fun x => sub (idx x)) R sep
      (fun x y ne => far _ _ (fun h => ne (inj h))) approx
    exact ⟨idx a,(e a).property,D,num,mass,det⟩
  obtain ⟨Y,D,_,ys,ds,hm,hg⟩ := pruneBucket node heavy hit step univ
  rw [card_univ, Fintype.card_fin] at ds
  exact ⟨Y,D,ys,ds,hm,fun a => hg a (mem_univ _)⟩

end Vale
