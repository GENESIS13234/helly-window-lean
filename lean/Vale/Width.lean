import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
The lower bound for the width of the transition. We use actual finite
colourings and convex hulls, including empty colour classes. The hypothesis
on E is just the Helly property for convex families indexed by the r colours.
-/

namespace Vale

open Finset

/-- If every bad word has at least r - h bad one-letter extensions, count
them using the disjoint fibres of the prefix map. -/
private theorem badCount {n r h : ℕ}
    (B : Finset (Fin n → Fin r)) (C : Finset (Fin (n + 1) → Fin r))
    (ext : ∀ c ∈ B, ∃ W : Finset (Fin r), W.card ≤ h ∧
      ∀ a ∉ W, Fin.snoc (α := fun _ => Fin r) c a ∈ C) :
    B.card * (r - h) ≤ C.card := by
  classical
  let sn (c : Fin n → Fin r) (a : Fin r) := Fin.snoc (α := fun _ => Fin r) c a
  let good (c) := univ.filter (fun a => sn c a ∈ C)
  let fibre (c) := (good c).image (sn c)
  have count (c) (hc : c ∈ B) : r - h ≤ (fibre c).card := by
    obtain ⟨W, size, outside⟩ := ext c hc
    have incl : univ \ W ⊆ good c :=
      fun a ha => mem_filter.mpr ⟨mem_univ _, outside a (mem_sdiff.mp ha).2⟩
    have inj : Function.Injective (sn c) := by
      intro a b he
      simpa only [sn, Fin.snoc_last] using congrFun he (Fin.last n)
    dsimp [fibre]
    rw [card_image_of_injective _ inj]
    refine le_trans ?_ (card_le_card incl)
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left size r
  have dis : (↑B : Set (Fin n → Fin r)).PairwiseDisjoint fibre := by
    intro c _ d _ ne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a, _, ea⟩ := mem_image.mp hz
    obtain ⟨b, _, eb⟩ := mem_image.mp hw
    apply ne
    funext j
    simpa only [sn, Fin.snoc_castSucc] using congrFun (ea.trans eb.symm) j.castSucc
  have all : B.biUnion fibre ⊆ C := by
    intro z hz
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp ha).2
  have sum : (∑ _c ∈ B, (r - h)) ≤ (B.biUnion fibre).card := by
    rw [card_biUnion dis]
    exact sum_le_sum count
  rw [sum_const, smul_eq_mul] at sum
  exact sum.trans (card_le_card all)

/-- The exact worst-case success probability is well defined even for
infinite E. Only finitely many different bad-word counts can occur. -/
theorem worstSuccessExists {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    (ne : E.Nonempty) (r t : ℕ) (hr : 0 < r) :
    ∃ bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r),
    (∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y}) ∧
    ∃ p : ℕ → ℝ, ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n) := by
  classical
  let bad (n : ℕ) (P : Fin n → ↥E) := univ.filter (fun c : Fin n → Fin r =>
    ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
  let hit (n k : ℕ) := ∃ P, (bad n P).card = k
  let top (n : ℕ) := Nat.findGreatest (hit n) (r^n)
  refine ⟨bad, ?_, fun n => 1 - (top n : ℝ) / (r : ℝ) ^ n, ?_⟩
  · intro n P c
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  intro n
  have bound (P) : (bad n P).card ≤ r ^ n := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (bad n P).card_le_univ
  obtain ⟨x, hx⟩ := ne
  let P₀ : Fin n → ↥E := fun _ => ⟨x, hx⟩
  have best : hit n (top n) := Nat.findGreatest_spec (bound P₀) (show hit n _ from ⟨P₀, rfl⟩)
  rw [sub_sub_cancel]
  constructor
  · obtain ⟨P, hp⟩ := best
    exact ⟨P, by rw [hp]⟩
  · rintro q ⟨P, rfl⟩
    have le : (bad n P).card ≤ top n :=
      Nat.le_findGreatest (bound P) (show hit n _ from ⟨P, rfl⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (pow_nonneg (Nat.cast_pos.mpr hr).le _)

/-- The exact append inequality for the worst success probability.
The bad event is defined using actual deletions and ordinary convex hulls.
The maximizing input may depend on the prefix length. -/
theorem appendFailure {V : Type*} [AddCommGroup V] [Module ℝ V] {h r t : ℕ}
    (E : Set V) (ne : E.Nonempty)
    (hr : h < r)
    (helly : ∀ C : Fin r → Set V, (∀ a, Convex ℝ (C a)) →
      (¬ ∃ x ∈ E, ∀ a, x ∈ C a) →
      ∃ W : Finset (Fin r), W.card ≤ h ∧ ¬ ∃ x ∈ E, ∀ a ∈ W, x ∈ C a)
    (bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r))
    (fails : ∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℕ → ℝ)
    (worst : ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n))
    (n k : ℕ) :
    (1 - p n) * (1 - (h : ℝ) / r) ^ k ≤ 1 - p (n + k) := by
  classical
  obtain ⟨y, hy⟩ := ne
  let z : ↥E := ⟨y, hy⟩
  have pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have ratio : 1 - (h : ℝ) / r = ((r - h : ℕ) : ℝ) / r := by
    rw [Nat.cast_sub hr.le, sub_div, div_self pos.ne']
  have step (m : ℕ) : (1 - p m) * (1 - (h : ℝ) / r) ≤ 1 - p (m + 1) := by
    obtain ⟨P, heq⟩ := (worst m).1
    let P' := Fin.snoc (α := fun _ => ↥E) P z
    have bound : (bad m P).card * (r - h) ≤ (bad (m+1) P').card := by
      apply badCount
      intro c hc
      obtain ⟨D, size, empty⟩ := (fails _ _ _).mp hc
      let U (a : Fin r) : Set V := {x | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = x}
      obtain ⟨W, few, miss⟩ := helly (fun a => convexHull ℝ (U a))
        (fun _ => convex_convexHull ℝ _) empty
      refine ⟨W, few, ?_⟩
      intro a ha
      let D' := D.map Fin.castSuccEmb
      let c' := Fin.snoc (α := fun _ => Fin r) c a
      apply (fails _ _ _).mpr
      refine ⟨D', by simpa only [D', card_map] using size, ?_⟩
      rintro ⟨x, hx, mem⟩
      apply miss
      refine ⟨x, hx, ?_⟩
      intro b hb
      have incl : {y | ∃ j, j ∉ D' ∧ c' j = b ∧ (P' j).val = y} ⊆ U b := by
        rintro w ⟨j, hj, col, val⟩
        induction j using Fin.lastCases with
        | last =>
          have he : a = b := by simpa only [c', Fin.snoc_last] using col
          exact (ha (he.symm ▸ hb)).elim
        | cast j =>
          have hn : j ∉ D := fun hD => hj (mem_map.mpr ⟨j, hD, rfl⟩)
          exact ⟨j, hn, by simpa only [c', Fin.snoc_castSucc] using col,
            by simpa only [P', Fin.snoc_castSucc] using val⟩
      exact convexHull_mono incl (mem b)
    apply le_trans _ ((worst (m+1)).2 (show ((bad (m+1) P').card : ℝ) / (r : ℝ) ^ (m+1) ∈
      {q : ℝ | ∃ Q, q = ((bad (m+1) Q).card : ℝ) / (r : ℝ) ^ (m+1)} from ⟨P', rfl⟩))
    rw [heq, ratio, ← mul_div_mul_comm, pow_succ, ← Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (mul_nonneg (pow_nonneg pos.le _) pos.le)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have nonneg : 0 ≤ 1 - (h : ℝ) / r := by
      rw [ratio]
      exact div_nonneg (Nat.cast_nonneg _) pos.le
    exact (mul_le_mul_of_nonneg_right ih nonneg).trans (step (n+k))

/-- A linear lower bound on the width in Theorem 1. The least indices
are defined over the positive integers. We telescope the one-step bound
to avoid a logarithmic approximation. -/
theorem widthLower {V : Type*} [AddCommGroup V] [Module ℝ V] {h r t : ℕ}
    (E : Set V) (ne : E.Nonempty)
    (hr : h < r)
    (helly : ∀ C : Fin r → Set V, (∀ a, Convex ℝ (C a)) →
      (¬ ∃ x ∈ E, ∀ a, x ∈ C a) →
      ∃ W : Finset (Fin r), W.card ≤ h ∧ ¬ ∃ x ∈ E, ∀ a ∈ W, x ∈ C a)
    (bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r))
    (fails : ∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℕ → ℝ)
    (worst : ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n))
    (hh : 0 < h) (ρ₁ ρ₂ : ℝ) (first : 0 < ρ₁) (inc : ρ₁ < ρ₂)
    (n₁ n₂ : ℕ) (q₁ : IsLeast {m : ℕ | 0 < m ∧ ρ₁ ≤ p m} n₁)
    (q₂ : IsLeast {m : ℕ | 0 < m ∧ ρ₂ ≤ p m} n₂) :
    ((ρ₂ - ρ₁) / h) * r - 1 < (n₂ : ℝ) - n₁ := by
  classical
  have rp : 0 < r := Nat.zero_lt_of_lt hr
  have pos : 0 < (r : ℝ) := Nat.cast_pos.mpr rp
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have bound (m) : 1 - p m ≤ 1 := by
    obtain ⟨P, he⟩ := (worst m).1
    rw [he, div_le_iff₀ (pow_pos pos m), one_mul, ← Nat.cast_pow, Nat.cast_le]
    simpa only [Fintype.card_fun, Fintype.card_fin] using (bad m P).card_le_univ
  have zero : p 0 ≤ 0 := by
    obtain ⟨x, hx⟩ := ne
    let P : Fin 0 → ↥E := fun _ => ⟨x, hx⟩
    have all : bad 0 P = univ := by
      apply eq_univ_of_forall
      intro c
      refine (fails 0 P c).mpr ⟨∅, by simp, ?_⟩
      rintro ⟨y, _, hy⟩
      have badmem := hy ⟨0, rp⟩
      have empty : {z | ∃ j, j ∉ (∅ : Finset (Fin 0)) ∧ c j = ⟨0, rp⟩ ∧ (P j).val = z} =
          (∅ : Set V) := by
        ext z
        exact iff_of_false (fun ⟨j, _⟩ => Fin.elim0 j) (Set.notMem_empty _)
      rw [empty, convexHull_empty] at badmem
      exact badmem
    have le : ((bad 0 P).card : ℝ) / (r : ℝ) ^ 0 ≤ 1 - p 0 :=
      (worst 0).2 (show ((bad 0 P).card : ℝ) / (r : ℝ) ^ 0 ∈
        {q : ℝ | ∃ Q, q = ((bad 0 Q).card : ℝ) / (r : ℝ) ^ 0} from ⟨P, rfl⟩)
    rw [all, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      Nat.cast_one, pow_zero, div_one] at le
    linarith only [le]
  have step (m : ℕ) : p (m+1) ≤ p m + (h : ℝ) / r := by
    have loss := appendFailure E ne hr helly bad fails p worst m 1
    rw [pow_one, mul_sub, mul_one] at loss
    have charge := mul_le_mul_of_nonneg_right (bound m) (div_pos hp pos).le
    linarith only [loss, charge]
  have many (m k : ℕ) : p (m+k) ≤ p m + (k : ℝ) * ((h : ℝ) / r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih, step (m+k)]
  have front : p (n₁ - 1) < ρ₁ := by
    by_cases h₀ : n₁ - 1 = 0
    · rw [h₀]
      exact zero.trans_lt first
    by_contra! early
    have le : n₁ ≤ n₁ - 1 := q₁.2
      (show n₁ - 1 ∈ {m : ℕ | 0 < m ∧ ρ₁ ≤ p m} from ⟨Nat.pos_of_ne_zero h₀, early⟩)
    omega
  obtain ⟨_, back⟩ := q₂.1
  have order : n₁ ≤ n₂ := q₁.2
    (show n₂ ∈ {m : ℕ | 0 < m ∧ ρ₁ ≤ p m} from ⟨q₂.1.1, inc.le.trans back⟩)
  have start : 1 ≤ n₁ := q₁.1.1
  have len : n₁ - 1 ≤ n₂ := by omega
  have diff := many (n₁ - 1) (n₂ - (n₁ - 1))
  rw [Nat.add_sub_of_le len, Nat.cast_sub len, Nat.cast_sub start, Nat.cast_one] at diff
  have leap : ρ₂ - ρ₁ < ((n₂ : ℝ) - (n₁ - 1)) * ((h : ℝ) / r) := by
    linarith only [diff, back, front]
  rw [← mul_div_assoc, lt_div_iff₀ pos] at leap
  rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hp]
  linarith only [leap]

end Vale
