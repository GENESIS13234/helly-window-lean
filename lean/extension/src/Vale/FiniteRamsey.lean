import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

namespace Vale

/-- Existence of a sufficient finite bound for a homogeneous set of vertices. -/
private def RamseyAt (k m c N : ℕ) : Prop :=
  ∀ (S : Finset ℕ), N ≤ S.card → ∀ col : Finset ℕ → Fin c,
    ∃ T ⊆ S, m ≤ T.card ∧ ∃ z : Fin c, ∀ U ⊆ T, U.card = k → col U = z

/-- A list of pivots whose outgoing hyperedges depend only on the first vertex.
The lower-arity Ramsey theorem allows us to select each pivot and thin the reservoir. -/
private theorem ramseyPivots (k c : ℕ) (hc : 0 < c)
    (H : ∀ m : ℕ, ∃ N : ℕ, RamseyAt k m c N) (n : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card → ∀ col : Finset ℕ → Fin c,
      ∃ T ⊆ S, n ≤ T.card ∧ ∃ f : ℕ → Fin c,
        ∀ U ⊆ T, U.card = k + 1 → ∀ a ∈ U, (∀ b ∈ U, a ≤ b) → col U = f a := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      intro S hS col
      refine ⟨∅, empty_subset S, by simp, fun _ => ⟨0, hc⟩, ?_⟩
      intro U hU hcard a ha hmin
      have : a ∈ (∅ : Finset ℕ) := hU ha
      simp at this
  | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := H N
      refine ⟨M + 1, ?_⟩
      intro S hS col
      have hS' : S.Nonempty := card_pos.mp (by omega)
      let x := S.min' hS'
      have hxS : x ∈ S := min'_mem S hS'
      have hErase : M ≤ (S.erase x).card := by
        rw [card_erase_of_mem hxS]
        omega
      obtain ⟨B, hB, hBcard, z, hz⟩ := hM (S.erase x) hErase (fun U => col (insert x U))
      obtain ⟨T, hT, hTcard, f, hf⟩ := hN B hBcard col
      have hxT : x ∉ T := by
        intro hx
        exact notMem_erase x S (hB (hT hx))
      have hTS : T ⊆ S := hT.trans (hB.trans (erase_subset x S))
      have hXS : insert x T ⊆ S := by
        intro b hb
        rcases mem_insert.mp hb with hb | hb
        · simpa [hb] using hxS
        · exact hTS hb
      refine ⟨insert x T, hXS, ?_, (fun a => if a = x then z else f a), ?_⟩
      · rw [card_insert_of_notMem hxT]
        omega
      intro U hU hUcard a ha hmin
      by_cases hxU : x ∈ U
      · have hle : x ≤ a := min'_le S a (hXS (hU ha))
        have hax : a = x := le_antisymm (hmin x hxU) hle
        have hUB : U.erase x ⊆ B := by
          intro b hb
          have hbu : b ∈ U := mem_of_mem_erase hb
          have hbx : b ≠ x := ne_of_mem_erase hb
          have hbt : b ∈ T := (mem_insert.mp (hU hbu)).resolve_left hbx
          exact hT hbt
        have hcard : (U.erase x).card = k := by
          rw [card_erase_of_mem hxU, hUcard]
          omega
        have hz' := hz (U.erase x) hUB hcard
        simp only [insert_erase hxU] at hz'
        simpa [hax] using hz'
      · have hUT : U ⊆ T := by
          intro b hb
          rcases mem_insert.mp (hU hb) with hb' | hb'
          · exact False.elim (hxU (hb' ▸ hb))
          · exact hb'
        have hax : a ≠ x := by
          intro he
          exact hxU (he ▸ ha)
        simpa [hax] using hf U hUT hUcard a ha hmin

/-- Finite hypergraph Ramsey theorem, for arbitrary arity, finite number of colours,
and target size. The homogeneous subset is not required to have exactly size (m). -/
theorem finiteHypergraphRamsey (k m c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card → ∀ col : Finset ℕ → Fin c,
      ∃ T ⊆ S, m ≤ T.card ∧ ∃ z : Fin c, ∀ U ⊆ T, U.card = k → col U = z := by
  change ∃ N : ℕ, RamseyAt k m c N
  induction k generalizing m with
  | zero =>
      refine ⟨m, ?_⟩
      intro S hS col
      refine ⟨S, Subset.rfl, hS, col ∅, ?_⟩
      intro U hU hcard
      rw [card_eq_zero.mp hcard]
  | succ k ih =>
      obtain ⟨N, hN⟩ := ramseyPivots k c hc ih (c * m + 1)
      refine ⟨N, ?_⟩
      intro S hS col
      obtain ⟨T, hT, hcard, f, hf⟩ := hN S hS col
      have hex : ∃ z : Fin c, m ≤ (T.filter (fun x => f x = z)).card := by
        by_contra! h
        have hsum : T.card = ∑ z : Fin c, (T.filter (fun x => f x = z)).card := by
          exact card_eq_sum_card_fiberwise (s := T) (t := univ) (f := f) (fun _ _ => mem_univ _)
        have hbound : (∑ z : Fin c, (T.filter (fun x => f x = z)).card) ≤
            ∑ _z : Fin c, m := by
          exact sum_le_sum (fun z _ => Nat.le_of_lt (h z))
        have hbound' : T.card ≤ c * m := by
          rw [hsum]
          simpa using hbound
        omega
      obtain ⟨z, hz⟩ := hex
      refine ⟨T.filter (fun x => f x = z), (filter_subset _ _).trans hT, hz, z, ?_⟩
      intro U hU hUC
      have hUNE : U.Nonempty := card_pos.mp (by omega)
      let a := U.min' hUNE
      have haU : a ∈ U := min'_mem U hUNE
      have ha : f a = z := (mem_filter.mp (hU haU)).2
      have hUT : U ⊆ T := hU.trans (filter_subset _ _)
      rw [hf U hUT hUC a haU (fun b hb => min'_le U b hb), ha]

/-- Simultaneous finite Ramsey theorem at every arity up to a fixed bound,
obtained by successively thinning the vertex set. -/
theorem finiteHypergraphRamseySimultaneous (h m c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card → ∀ col : ℕ → Finset ℕ → Fin c,
      ∃ T ⊆ S, m ≤ T.card ∧ ∀ k ≤ h, ∃ z : Fin c,
        ∀ U ⊆ T, U.card = k → col k U = z := by
  induction h with
  | zero =>
      refine ⟨m, ?_⟩
      intro S hS col
      refine ⟨S, Subset.rfl, hS, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      refine ⟨col 0 ∅, ?_⟩
      intro U hU hcard
      rw [card_eq_zero.mp hcard]
  | succ h ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := finiteHypergraphRamsey (h + 1) N c hc
      refine ⟨M, ?_⟩
      intro S hS col
      obtain ⟨B, hB, hBcard, z, hz⟩ := hM S hS (col (h + 1))
      obtain ⟨T, hT, hTcard, hall⟩ := hN B hBcard col
      refine ⟨T, hT.trans hB, hTcard, ?_⟩
      intro k hk
      by_cases hkh : k ≤ h
      · exact hall k hkh
      · have he : k = h + 1 := by omega
        subst k
        exact ⟨z, fun U hU hUC => hz U (hU.trans hT) hUC⟩

end Vale
