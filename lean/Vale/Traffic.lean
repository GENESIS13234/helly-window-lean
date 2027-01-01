import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset

/-!
Scale counts in the completion of Theorem 3. A finite forest is encoded
by label indices, roots, a parent map, and a list of surviving parents
for each bucket. The map at roots is irrelevant. No bound on the number
of occupied buckets or on the depth of the forest enters the final count.
-/

namespace Vale

open Finset

/-- A family indexed by at most k elements, with at most B entries per
index, contributes at most k B elements to the union. -/
private theorem unionCount {α β : Type*} [DecidableEq β] {k B : ℕ}
    (P : Finset α) (A : α → Finset β)
    (size : P.card ≤ k) (fan : ∀ p, (A p).card ≤ B) :
    (P.biUnion A).card ≤ k * B := by
  calc
    _ ≤ ∑ p ∈ P, (A p).card := card_biUnion_le
    _ ≤ P.card • B := sum_le_card_nsmul P _ _ fun p _ => fan p
    _ ≤ k * B := Nat.mul_le_mul_right B size

/-- If each nonroot arrival had a surviving parent one to D buckets
earlier, at most roots.card + D k B nodes arrive. The set S can also
be the set of all terminal nodes after assigning a common last index. -/
theorem incomingBound {M D k B : ℕ}
    (roots : Finset (Fin M)) (parent : Fin M → Fin M)
    (bucket : Fin M → ℕ) (survive : ℕ → Finset (Fin M))
    (kept : ∀ p, p ∉ roots → parent p ∈ survive (bucket (parent p)))
    (scarce : ∀ d, (survive d).card ≤ k)
    (fan : ∀ p, (univ.filter (fun x => x ∉ roots ∧ parent x = p)).card ≤ B)
    (j : ℕ) (S : Finset (Fin M))
    (window : ∀ x ∈ S, x ∉ roots → bucket (parent x) < j ∧ j ≤ bucket (parent x) + D) :
    S.card ≤ roots.card + D * k * B := by
  let prev (t : ℕ) := survive (j - (t + 1))
  let P := (range D).biUnion prev
  let kids (p) := univ.filter (fun x => x ∉ roots ∧ parent x = p)
  have ps : P.card ≤ D * k := unionCount _ prev (card_range D).le (fun _ => scarce _)
  have sub : S ⊆ roots ∪ P.biUnion kids := by
    intro x hx
    by_cases hr : x ∈ roots
    · exact mem_union_left _ hr
    obtain ⟨low, high⟩ := window x hx hr
    have mem : parent x ∈ P := by
      let t := j - bucket (parent x) - 1
      have key : j - (t + 1) = bucket (parent x) := by unfold t; omega
      refine mem_biUnion.mpr ⟨t, mem_range.mpr (by unfold t; omega), ?_⟩
      unfold prev
      rw [key]
      exact kept x hr
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨parent x, mem, mem_filter.mpr ⟨mem_univ _, hr, rfl⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (unionCount P kids ps fan) _))

/-- A lower scale ratio prevents jumps to arbitrarily fine buckets.
D is any integer such that 2^D c ≥ 1. -/
private theorem depthLimit {d j D : ℕ} {p w c : ℝ}
    (p0 : 0 ≤ p) (w0 : 0 ≤ w) (lower : 1 < 2^(d+1) * p)
    (upper : 2^j * w ≤ 1) (ratio : c * p ≤ w)
    (cut : 1 ≤ 2^D * c) : j ≤ d + D := by
  by_contra! no
  have pow : (2 : ℝ)^(d+1+D) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
  have limit : 1 < (1 : ℝ) := calc
    1 < 2^(d+1) * p := lower
    _ ≤ 2^(d+1) * ((2^D * c) * p) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p0 cut) (by positivity)
    _ = 2^(d+1+D) * (c * p) := by rw [pow_add]; ring
    _ ≤ 2^(d+1+D) * w := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ ≤ 2^j * w := mul_le_mul_of_nonneg_right pow w0
    _ ≤ 1 := upper
  exact lt_irrefl _ limit

/-- An active child of scale at most half the parent scale belongs to
a later bucket. The open lower endpoint of the bucket matters here. -/
private theorem depthAdvance {d j : ℕ} {p w : ℝ}
    (p0 : 0 ≤ p) (upper : 2^d * p ≤ 1)
    (lower : 1 < 2^(j+1) * w) (half : 2 * w ≤ p) : d < j := by
  by_contra! no
  have pow : (2 : ℝ)^j ≤ 2^d := pow_le_pow_right₀ (by norm_num) no
  have limit : 1 < (1 : ℝ) := calc
    1 < 2^(j+1) * w := lower
    _ = 2^j * (2 * w) := by rw [pow_succ, mul_assoc]
    _ ≤ 2^j * p := mul_le_mul_of_nonneg_left half (by positivity)
    _ ≤ 2^d * p := mul_le_mul_of_nonneg_right pow p0
    _ ≤ 1 := upper
  exact lt_irrefl _ limit

/-- Count all entries in each active dyadic bucket and all terminal nodes
*combined*. Here last is the bucket containing ε and bucket records the
indices of parents that actually split. Each nonroot comes from such a
parent. The terminal estimate costs at most one extra parent bucket. -/
theorem dyadicTraffic {M D k B : ℕ}
    (roots : Finset (Fin M)) (parent : Fin M → Fin M)
    (bucket : Fin M → ℕ) (survive : ℕ → Finset (Fin M))
    (kept : ∀ p, p ∉ roots → parent p ∈ survive (bucket (parent p)))
    (scarce : ∀ d, (survive d).card ≤ k)
    (fan : ∀ p, (univ.filter (fun x => x ∉ roots ∧ parent x = p)).card ≤ B)
    (w : Fin M → ℝ) (ε c : ℝ) (last : ℕ)
    (positive : ∀ x, 0 < w x) (cut : 1 ≤ 2^D * c)
    (threshold : 1 < 2^(last+1) * ε ∧ 2^last * ε ≤ 1)
    (split : ∀ x, x ∉ roots → ε < w (parent x) ∧
      1 < 2^(bucket (parent x)+1) * w (parent x) ∧
      2^(bucket (parent x)) * w (parent x) ≤ 1 ∧
      c * w (parent x) ≤ w x ∧ 2 * w x ≤ w (parent x)) :
    (∀ j : ℕ, (univ.filter (fun x => ε < w x ∧
      1 < 2^(j+1) * w x ∧ 2^j * w x ≤ 1)).card ≤ roots.card + D * k * B) ∧
    (univ.filter (fun x => w x ≤ ε)).card ≤ roots.card + (D+1) * k * B := by
  constructor
  · intro j
    apply incomingBound roots parent bucket survive kept scarce fan j
    intro x hx hr
    obtain ⟨_, _, low, high⟩ := mem_filter.mp hx
    obtain ⟨_, lo, hi, ratio, half⟩ := split x hr
    exact ⟨depthAdvance (positive _).le hi low half,
      depthLimit (positive _).le (positive _).le lo high ratio cut⟩
  · apply incomingBound roots parent bucket survive kept scarce fan (last+1)
    intro x hx hr
    obtain ⟨active, lo, hi, ratio, _⟩ := split x hr
    have bound : 2^last * w x ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (by positivity)).trans threshold.2
    have jump := depthLimit (positive _).le (positive _).le lo bound ratio cut
    refine ⟨?_, by omega⟩
    by_contra! no
    have pow : (2 : ℝ)^(last+1) ≤ 2^(bucket (parent x)) :=
      pow_le_pow_right₀ (by norm_num) no
    exact threshold.1.not_ge
      ((mul_le_mul_of_nonneg_left active.le (by positivity)).trans
        ((mul_le_mul_of_nonneg_right pow (positive _).le).trans hi))

end Vale
