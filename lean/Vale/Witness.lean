import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
The witness-site construction in Section 7. The vector space may have
arbitrary dimension. Sites and colours are indexed separately, so repeated
placements retain all their labels. There are r + 1 colours.
-/

namespace Vale

open Finset

/-- At the chosen sites, surviving hulls meet on E exactly when one site
retains a label of every colour. The common point can depend on the deletion. -/
theorem witnessIntersection {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) (D : Finset (Fin n)) :
    (∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}) ↔
      ∃ i, ∀ c, ∃ a, a ∉ D ∧ colour a = c ∧ site a = i := by
  constructor
  · rintro ⟨x, hx, hall⟩
    have missing : ∃ i, x ∉ C i := by
      by_contra! no
      exact miss ⟨x, hx, no⟩
    obtain ⟨i, hi⟩ := missing
    refine ⟨i, ?_⟩
    intro c
    by_contra hn
    apply hi
    refine (mem_convexHull_iff.mp (hall c)) (C i) ?_ (hc i)
    rintro y ⟨a, ha, hcol, rfl⟩
    exact others _ _ (fun e => hn ⟨a, ha, hcol, e⟩)
  · rintro ⟨i, hi⟩
    refine ⟨z i, hz i, ?_⟩
    intro c
    obtain ⟨a, ha, hcol, hs⟩ := hi c
    exact subset_convexHull ℝ _ ⟨a, ha, hcol, congrArg z hs⟩

/-- The exact minimum number of label deletions that destroy intersection
on the witness configuration, with no restriction on site occupancies. -/
theorem witnessDepth {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) :
    IsLeast {m : ℕ | ∃ D : Finset (Fin n), D.card = m ∧
      ¬ ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}}
      (∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
        (univ.filter (fun a => site a = i ∧ colour a = c)).card)) := by
  let X (i : Fin h) (c : Fin (r+1)) := univ.filter (fun a => site a = i ∧ colour a = c)
  let minimum (i : Fin h) := univ.inf' univ_nonempty (fun c => (X i c).card)
  have dis (f : Fin h → Fin (r+1)) :
      (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint (fun i => X i (f i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a hai haj
    exact ne ((mem_filter.mp hai).2.1.symm.trans (mem_filter.mp haj).2.1)
  constructor
  · -- Remove precisely a least frequent colour at each site.
    have argmin (i : Fin h) : ∃ c, minimum i = (X i c).card := by
      obtain ⟨c, _, he⟩ := exists_mem_eq_inf' univ_nonempty (fun c => (X i c).card)
      exact ⟨c, he⟩
    let f (i) := (argmin i).choose
    let D := univ.biUnion (fun i => X i (f i))
    refine ⟨D, ?_, ?_⟩
    · exact (card_biUnion (dis f)).trans
        (sum_congr rfl fun i _ => (argmin i).choose_spec.symm)
    · intro common
      obtain ⟨i, hi⟩ :=
        (witnessIntersection E C z hc miss hz others site colour D).mp common
      obtain ⟨a, ha, hcol, hs⟩ := hi (f i)
      exact ha (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hs, hcol⟩⟩)
  · -- Any destructive deletion must contain an entire colour class at each site.
    rintro m ⟨D, rfl, failure⟩
    have existsLost (i : Fin h) : ∃ c, X i c ⊆ D := by
      by_contra no
      apply failure
      apply (witnessIntersection E C z hc miss hz others site colour D).mpr
      refine ⟨i, ?_⟩
      intro c
      by_contra hn
      refine no ⟨c, ?_⟩
      intro a ha
      obtain ⟨_, hs, hcol⟩ := mem_filter.mp ha
      exact Classical.byContradiction (fun hD => hn ⟨a, hD, hcol, hs⟩)
    let f (i) := (existsLost i).choose
    have incl : univ.biUnion (fun i => X i (f i)) ⊆ D := by
      intro a ha
      obtain ⟨i, _, hx⟩ := mem_biUnion.mp ha
      exact (existsLost i).choose_spec hx
    apply le_trans _ (card_le_card incl)
    rw [card_biUnion (dis f)]
    exact sum_le_sum fun i _ => inf'_le (fun c => (X i c).card) (mem_univ (f i))

/-- The shared deletion budget gives a strict inequality on the sum of
minimum occupancies. Empty colours and empty sites need no special case. -/
theorem witnessTolerance {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) (t : ℕ) :
    (∀ D : Finset (Fin n), D.card ≤ t →
      ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}) ↔
      t < ∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
        (univ.filter (fun a => site a = i ∧ colour a = c)).card) := by
  obtain ⟨⟨D, eq, fails⟩, lower⟩ := witnessDepth E C z hc miss hz others site colour
  constructor
  · intro success
    exact lt_of_not_ge fun le => fails (success D (eq.le.trans le))
  · intro ht S hs
    by_contra bad
    exact ht.not_ge ((lower (show S.card ∈ _ from ⟨S, rfl, bad⟩)).trans hs)

/-- Minimality of the Helly number supplies a family with the exact
witness hypotheses above. The chosen sites are necessarily distinct. -/
theorem witnessSites {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (E : Set V) (positive : 0 < h)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h) :
    ∃ (C : Fin h → Set V) (z : Fin h → V),
      (∀ i, Convex ℝ (C i)) ∧ (¬ ∃ x ∈ E, ∀ i, x ∈ C i) ∧
      (∀ i, z i ∈ E) ∧ (∀ i j, i ≠ j → z i ∈ C j) ∧ Function.Injective z := by
  classical
  have obstruction : ∃ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) ∧
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) ∧
      ∀ T ⊆ S, T.card < h → ∃ x ∈ E, ∀ F ∈ T, x ∈ F := by
    by_contra hn
    have le : h ≤ h - 1 := by
      apply helly.2
      intro S cv miss
      by_contra small
      refine hn ⟨S, cv, miss, ?_⟩
      intro T sub card
      by_contra no
      exact small ⟨T, sub, by omega, no⟩
    omega
  obtain ⟨S, cv, miss, minS⟩ := obstruction
  obtain ⟨T, sub, le, bad⟩ := helly.1 S cv miss
  have card : T.card = h := le_antisymm le (le_of_not_gt (fun lt => bad (minS T sub lt)))
  let e : Fin h ≃ ↥T :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥T = h by rw [Fintype.card_coe, card])).symm
  let C (i) := (e i).val
  have fail : ¬ ∃ x ∈ E, ∀ i, x ∈ C i := by
    rintro ⟨x, hx, all⟩
    apply bad
    refine ⟨x, hx, ?_⟩
    intro F hf
    obtain ⟨i, hi⟩ := e.surjective ⟨F, hf⟩
    have eq : C i = F := congrArg Subtype.val hi
    exact eq ▸ all i
  have point (i) : ∃ x ∈ E, ∀ j, i ≠ j → x ∈ C j := by
    have lt : (T.erase (C i)).card < h := by
      rw [card_erase_of_mem (show C i ∈ T from (e i).property), card]
      omega
    obtain ⟨x, hx, good⟩ := minS _ ((erase_subset (C i) T).trans sub) lt
    refine ⟨x, hx, ?_⟩
    intro j ne
    apply good
    refine mem_erase.mpr ⟨?_, (e j).property⟩
    intro eq
    exact ne (e.injective (Subtype.ext eq.symm))
  let z (i) := (point i).choose
  have hz (i) : z i ∈ E := (point i).choose_spec.1
  have other (i j) (ne : i ≠ j) : z i ∈ C j := (point i).choose_spec.2 j ne
  refine ⟨C, z, fun i => cv _ (sub (e i).property), fail, hz, other, ?_⟩
  intro i j eq
  by_contra ne
  refine fail ⟨z i, hz i, ?_⟩
  intro k
  by_cases hki : k = i
  · rw [hki, eq]
    exact other j i (Ne.symm ne)
  · exact other i k (Ne.symm hki)

/-- From the finite Helly number alone, a single injective list of sites
works for all sample sizes, colour counts, placements and colourings. -/
theorem hellyWitnessDepth {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (E : Set V) (nonempty : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h) :
    ∃ z : Fin h → V, Function.Injective z ∧ (∀ i, z i ∈ E) ∧
      ∀ (n r : ℕ) (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)),
        IsLeast {m : ℕ | ∃ D : Finset (Fin n), D.card = m ∧
          ¬ ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}}
          (∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
            (univ.filter (fun a => site a = i ∧ colour a = c)).card)) := by
  classical
  have positive : 0 < h := by
    have cv : ∀ F ∈ ({∅} : Finset (Set V)), Convex ℝ F := by
      intro F hF
      rw [mem_singleton.mp hF]
      exact convex_empty
    have miss : ¬ ∃ x ∈ E, ∀ F ∈ ({∅} : Finset (Set V)), x ∈ F := by
      rintro ⟨x, _, hx⟩
      exact hx ∅ (mem_singleton_self _)
    obtain ⟨T, _, size, bad⟩ := helly.1 _ cv miss
    have tpos : T.Nonempty := by
      by_contra no
      obtain ⟨x, hx⟩ := nonempty
      exact bad ⟨x, hx, fun F hf => (no ⟨F, hf⟩).elim⟩
    exact lt_of_lt_of_le (card_pos.mpr tpos) size
  obtain ⟨C, z, hc, miss, hz, others, inj⟩ := witnessSites E positive helly
  exact ⟨z, inj, hz, fun _ _ site colour =>
    witnessDepth E C z hc miss hz others site colour⟩

end Vale
