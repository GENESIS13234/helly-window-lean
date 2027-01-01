import Vale.WindowTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Exact deterministic reductions used by the companion manuscript,
"The Helly number as a threshold for random Tverberg partitions",
Sections 7–9.  These lemmas do not constitute the small-deviation
probability theorem or its Euclidean Fourier energy lemma.
-/

namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Labels of a specified colour that lie on a chosen side. -/
def hits {V : Type*} {E : Set V} {n r : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    (a : Fin r) (H : Set V) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => colour j = a ∧ (P j).val ∈ H)

/-- Every colour in a successful colouring carries at least t+1
labels, because its entire class is an admissible deletion otherwise. -/
theorem colour_size_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Set V} {n r t : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    (a : Fin r) (success : ¬ WindowFail E t P colour) :
    t+1 ≤ (univ.filter (fun j => colour j = a)).card := by
  classical
  by_contra! hn
  apply success
  let D := univ.filter (fun j => colour j = a)
  have hd : D.card ≤ t := by
    dsimp [D]
    omega
  refine ⟨D, hd, ?_⟩
  rintro ⟨x, hx, hall⟩
  have he : {y | ∃ j : Fin n, j ∉ D ∧ colour j = a ∧ (P j).val = y} = ∅ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, hcol, hy⟩
    exact hj (mem_filter.mpr ⟨mem_univ _, hcol⟩)
  have hx' := hall a
  rw [he, convexHull_empty] at hx'
  exact hx'

/-- The exact obstruction n<r(t+1), equivalently m−t<1 for
positive r. No probability approximation enters this argument. -/
theorem successful_size_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Set V} {n r t : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    (success : ¬ WindowFail E t P colour) :
    r*(t+1) ≤ n := by
  classical
  let X (a : Fin r) := univ.filter (fun j => colour j = a)
  have dis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint X := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro j hj hk
    exact hab ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
  have hcover : univ.biUnion X = univ := by
    ext j
    simp [X]
  have hsum : ∑ a, (X a).card = n := by
    rw [← card_biUnion dis, hcover, card_univ, Fintype.card_fin]
  calc
    _ = ∑ _a : Fin r, (t+1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ a, (X a).card := sum_le_sum (fun a _ =>
      colour_size_lower P colour a success)
    _ = n := hsum

theorem worst_success_zero_of_size {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {n r t : ℕ} (hr : 0 < r)
    (hn : n < r*(t+1)) :
    windowWorst E r t n = 0 := by
  classical
  obtain ⟨⟨P, hP⟩, _⟩ := windowWorst_spec E ne r t n hr
  have hbad : windowBad E r t n P = univ := by
    ext c
    rw [windowBad_spec]
    simp only [mem_univ, iff_true]
    by_contra hsuccess
    exact (not_le_of_gt hn) (successful_size_lower P c hsuccess)
  have hp : ((r : ℝ)^n) ≠ 0 := by positivity
  simp [hbad, Fintype.card_fun, hp] at hP
  linarith

/-- Manifest form s<1 in the manuscript. -/
theorem worst_success_zero_of_small_excess {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {n r t : ℕ} (hr : 0 < r)
    (hs : (n:ℝ)/r-(t:ℝ) < 1) : windowWorst E r t n = 0 := by
  apply worst_success_zero_of_size E ne hr
  have hr' : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have h : (n:ℝ) < ((t:ℝ)+1)*(r:ℝ) :=
    (div_lt_iff₀ hr').mp (by linarith)
  rw [mul_comm] at h
  exact_mod_cast h

/-- Wrong-side labels in one oriented two-colour cut. -/
def cutWrong {V : Type*} {E : Set V} {n r : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    (a b : Fin r) (H : Set V) : Finset (Fin n) :=
  hits P colour a Hᶜ ∪ hits P colour b H

/-- Deleting the wrong-side labels gives two disjoint surviving
convex hulls.  Thus tolerance implies at least t+1 wrong-side labels
for each orientation of any convex cut with convex complement. -/
theorem cutWrong_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Set V} {n r t : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    {a b : Fin r} (hab : a ≠ b) {H : Set V}
    (hH : Convex ℝ H) (hHc : Convex ℝ Hᶜ)
    (success : ¬ WindowFail E t P colour) :
    t < (cutWrong P colour a b H).card := by
  classical
  by_contra! ht
  apply success
  refine ⟨cutWrong P colour a b H, ht, ?_⟩
  rintro ⟨x, hx, hall⟩
  have ha : x ∈ H := by
    refine (mem_convexHull_iff.mp (hall a)) H ?_ hH
    rintro y ⟨j, hj, hcol, rfl⟩
    by_contra hn
    exact hj (mem_union_left _ (by simpa [hits, hcol, Set.mem_compl_iff] using hn))
  have hb : x ∈ Hᶜ := by
    refine (mem_convexHull_iff.mp (hall b)) Hᶜ ?_ hHc
    rintro y ⟨j, hj, hcol, rfl⟩
    by_contra hn
    have hmem : (P j).val ∈ H := by simpa using hn
    exact hj (mem_union_right _ (by simp [hits, hcol, hmem]))
  exact hb ha

/-- The two oriented error classes partition all labels in colours
a and b, independently of repeated locations. -/
theorem cutWrong_partition {V : Type*} {E : Set V} {n r : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    {a b : Fin r} (hab : a ≠ b) (H : Set V) :
    (cutWrong P colour a b H).card +
      (cutWrong P colour b a H).card =
      (univ.filter (fun j => colour j = a ∨ colour j = b)).card := by
  classical
  have hd : Disjoint (cutWrong P colour a b H) (cutWrong P colour b a H) := by
    rw [disjoint_left]
    intro j hj hk
    simp only [cutWrong, hits, mem_union, mem_filter, mem_univ, true_and,
      Set.mem_compl_iff] at hj hk
    rcases hj with ⟨hja, hjh⟩ | ⟨hjb, hjh⟩
    · rcases hk with ⟨hkb, hkh⟩ | ⟨hka, hkh⟩
      · exact hab (hja.symm.trans hkb)
      · exact hjh hkh
    · rcases hk with ⟨hkb, hkh⟩ | ⟨hka, hkh⟩
      · exact hkh hjh
      · exact hab (hka.symm.trans hjb)
  have hun : cutWrong P colour a b H ∪ cutWrong P colour b a H =
      univ.filter (fun j => colour j = a ∨ colour j = b) := by
    ext j
    simp only [cutWrong, hits, mem_union, mem_filter, mem_univ, true_and, Set.mem_compl_iff]
    by_cases h : (P j).val ∈ H <;> simp [h, or_comm]
  rw [← Finset.card_union_of_disjoint hd, hun]

/-- The manuscript's pair bound (equation (pair)) in a count form:
the signed correlation is right-side labels minus wrong-side labels.
Here M is exactly the number of labels in these two colours. -/
theorem pair_cut_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Set V} {n r t : ℕ}
    (P : Fin n → ↥E) (colour : Fin n → Fin r)
    {a b : Fin r} (hab : a ≠ b) {H : Set V}
    (hH : Convex ℝ H) (hHc : Convex ℝ Hᶜ)
    (success : ¬ WindowFail E t P colour) :
    |((cutWrong P colour b a H).card : ℤ) -
      ((cutWrong P colour a b H).card : ℤ)| ≤
      ((univ.filter (fun j => colour j = a ∨ colour j = b)).card : ℤ) -
        2*(t : ℤ) - 2 := by
  have h1 := cutWrong_lower P colour hab hH hHc success
  have h2 := cutWrong_lower P colour hab.symm hH hHc success
  have he := cutWrong_partition P colour hab H
  rw [abs_le]
  omega

/-- Unnormalized scalar two-sample variance identity. -/
theorem scalar_pair_variance {I : Type*} [Fintype I]
    (v : I → ℝ) :
    (∑ i, ∑ j, (v i - v j)^2) =
      2 * (Fintype.card I : ℝ) * (∑ i, (v i)^2)
        - 2*(∑ i, v i)^2 := by
  classical
  calc
    (∑ i, ∑ j, (v i - v j)^2) =
        ∑ i, ((Fintype.card I : ℝ) * (v i)^2
          - 2 * v i * (∑ j, v j) + (∑ j, (v j)^2)) := by
        apply sum_congr rfl
        intro i _
        simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
        simp [nsmul_eq_mul]
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have hx : (∑ i, 2 * v i * (∑ j, v j)) = 2*(∑ i, v i)^2 := by
        rw [← sum_mul, ← mul_sum]
        ring
      rw [hx]
      simp [nsmul_eq_mul]
      ring

/-- Scalar multiplicity lower bound in the existence proof:
if each site has mean occupancy at most 2/3, integrality implies
the pair-square sum is at least (2/3)·ell times the total mass. -/
theorem integer_pair_variance_lower {I : Type*} [Fintype I]
    (v : I → ℕ)
    (hmean : 3*(∑ i, (v i : ℝ)) ≤ 2*(Fintype.card I : ℝ)) :
    (2:ℝ)/3 * (Fintype.card I : ℝ) * (∑ i, (v i : ℝ)) ≤
       ∑ i, ∑ j, ((v i : ℝ) - (v j : ℝ))^2 := by
  classical
  rw [scalar_pair_variance (fun i => (v i : ℝ))]
  have hsq (i : I) : (v i : ℝ) ≤ (v i : ℝ)^2 := by
    by_cases hz : v i = 0
    · simp [hz]
    · have hv : (1:ℝ) ≤ (v i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show (0:ℝ) ≤ (v i : ℝ) by positivity)]
  have hs : (∑ i, (v i : ℝ)) ≤ ∑ i, (v i : ℝ)^2 := sum_le_sum (fun i _ => hsq i)
  have hnon : 0 ≤ ∑ i, (v i : ℝ) := sum_nonneg (fun i _ => by positivity)
  have hcard : (0:ℝ) ≤ (Fintype.card I : ℝ) := by positivity
  have hstep₁ := mul_le_mul_of_nonneg_left hs hcard
  have hstep₂ := mul_le_mul_of_nonneg_right hmean hnon
  nlinarith only [hstep₁, hstep₂]

/-- The exact grid variance estimate used to contradict the energy
bound in the companion existence lower-bound argument.  No geometric
energy estimate is assumed in this lemma. -/
theorem grid_pair_variance_lower {I X : Type*} [Fintype I] [Fintype X]
    (v : I → X → ℕ) (t : ℕ)
    (hmean : ∀ x, 3*(∑ i, (v i x : ℝ)) ≤ 2*(Fintype.card I : ℝ))
    (hsize : ∀ i, t+1 ≤ ∑ x, v i x) :
    (2:ℝ)/3 * (Fintype.card I : ℝ)^2 * ((t:ℝ)+1) ≤
      ∑ i, ∑ j, ∑ x, ((v i x : ℝ) - (v j x : ℝ))^2 := by
  classical
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) =>
      integer_pair_variance_lower (fun i => v i x) (hmean x))
  rw [← mul_sum] at hsum
  have hexchange : (∑ x : X, ∑ i : I, ∑ j : I, ((v i x : ℝ) - (v j x : ℝ))^2) =
      ∑ i : I, ∑ j : I, ∑ x : X, ((v i x : ℝ) - (v j x : ℝ))^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [hexchange, sum_comm] at hsum
  have htotal : ((Fintype.card I : ℝ)*((t:ℝ)+1)) ≤ ∑ i : I, ∑ x : X, (v i x : ℝ) := by
    calc
      _ = ∑ i : I, ((t:ℝ)+1) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun i _ => by exact_mod_cast hsize i)
  calc
    _ = ((2:ℝ)/3*(Fintype.card I : ℝ)) *
        ((Fintype.card I : ℝ)*((t:ℝ)+1)) := by ring
    _ ≤ ((2:ℝ)/3*(Fintype.card I : ℝ)) * (∑ i : I, ∑ x : X, (v i x : ℝ)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ ≤ _ := hsum

/-- Exact deterministic contradiction after the grid energy estimate
is available. This isolates, rather than assumes as a theorem, the
unformalized Fourier estimate. -/
theorem grid_energy_contradiction {I X : Type*} [Fintype I] [Fintype X]
    [Nonempty I] (v : I → X → ℕ) (t : ℕ) (B : ℝ)
    (hmean : ∀ x, 3*(∑ i, (v i x : ℝ)) ≤ 2*(Fintype.card I : ℝ))
    (hsize : ∀ i, t+1 ≤ ∑ x, v i x)
    (hB : B < (2:ℝ)/3*((t:ℝ)+1))
    (henergy : ∀ i j, (∑ x, ((v i x : ℝ) - (v j x : ℝ))^2) ≤ B) :
    False := by
  classical
  have hc : (0:ℝ) < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hupper : (∑ i, ∑ j, ∑ x, ((v i x : ℝ) - (v j x : ℝ))^2) ≤
      (Fintype.card I : ℝ)^2 * B := by
    calc
      _ ≤ ∑ i : I, ∑ j : I, B :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => henergy i j))
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hlower := grid_pair_variance_lower v t hmean hsize
  have hcontra := hlower.trans hupper
  have hpos : 0 < (Fintype.card I : ℝ)^2 := by positivity
  have hstrict := mul_lt_mul_of_pos_right hB hpos
  nlinarith only [hcontra, hstrict]

/-- A grid with at least 4n/r distinct sites supports a placement
of n labelled points with at most r/2 points at every site.
Use a finite injection into sites × ceil(r/4), which avoids any
implicit rounding assumptions, including the cases r=2,3. -/
theorem grid_capacity_allocation {n q r : ℕ} (hr : 2 ≤ r)
    (hcap : 4*n ≤ q*r) :
    ∃ site : Fin n → Fin q,
      ∀ x, 2*(univ.filter (fun j => site j = x)).card ≤ r := by
  classical
  let k := (r+3)/4
  have hk : r ≤ 4*k := by dsimp [k]; omega
  have hk' : 2*k ≤ r := by dsimp [k]; omega
  have hn : n ≤ q*k := by
    have hh := Nat.mul_le_mul_left q hk
    have hh' : q*r ≤ 4*(q*k) := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin q × Fin k) by simpa using hn)
  let site (j : Fin n) := (e j).1
  refine ⟨site, ?_⟩
  intro x
  let T := univ.filter (fun j => site j = x)
  have hinj : Function.Injective (fun j : ↥T => (e j.val).2) := by
    intro i j eq
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · have hi := (mem_filter.mp i.property).2
      have hj := (mem_filter.mp j.property).2
      exact hi.trans hj.symm
    · exact eq
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  change 2*T.card ≤ r
  omega

/-- Capacity ≤r/2 per site and a selected group of at least 3r/4
classes imply the exact mean-occupancy hypothesis used above. -/
theorem grid_mean_of_capacity {I X : Type*} [Fintype I] [Fintype X]
    (v : I → X → ℕ) (r : ℝ)
    (hlarge : 3*r ≤ 4*(Fintype.card I : ℝ))
    (hcapacity : ∀ x, 2*(∑ i, (v i x : ℝ)) ≤ r) :
    ∀ x, 3*(∑ i, (v i x : ℝ)) ≤ 2*(Fintype.card I : ℝ) := by
  intro x
  linarith [hcapacity x]

/-- Exact entropy-to-collision inequality used in the biased-split
lemma. The entropy is in nats; this is equivalent to the manuscript's
base-two expression after converting units.  Zero-mass atoms are
allowed (their contributions vanish), regardless of Lean's log 0 value. -/
theorem entropy_collision {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    Real.exp (∑ i, p i * Real.log (p i)) ≤ ∑ i, (p i)^2 := by
  classical
  let μ := ∑ i, p i * Real.log (p i)
  have hpoint (i : I) : p i * (1+(Real.log (p i)-μ)) ≤
      p i * Real.exp (Real.log (p i)-μ) := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    linarith [Real.add_one_le_exp (Real.log (p i)-μ)]
  have hl : (∑ i, p i * (1+(Real.log (p i)-μ))) = 1 := by
    simp_rw [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    rw [hsum]
    dsimp [μ]
    ring
  have hr : (∑ i, p i * Real.exp (Real.log (p i)-μ)) =
      (∑ i, (p i)^2) / Real.exp μ := by
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Real.exp_sub]
    by_cases hz : p i = 0
    · simp [hz]
    · rw [Real.exp_log (lt_of_le_of_ne (hp i) (Ne.symm hz))]
      ring
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => hpoint i)
  rw [hl, hr] at h
  have h' := (le_div_iff₀ (Real.exp_pos μ)).mp h
  simpa [μ] using h'

/-- Markov counting for excess labels: a family of nonnegative
excesses of total ≤ r*s can have at most r/k entries above k*s.
This is a finite deterministic inequality, not a probabilistic estimate. -/
theorem excess_count {I : Type*} [Fintype I] (excess : I → ℝ)
    (r s k : ℝ) (hs : 0 < s) (hk : 0 < k)
    (hnon : ∀ i, 0 ≤ excess i)
    (htotal : (∑ i, excess i) ≤ r*s) :
    ((univ.filter (fun i => k*s < excess i)).card : ℝ)*k ≤ r := by
  classical
  let bad := univ.filter (fun i => k*s < excess i)
  have hb : ((bad.card : ℝ)*(k*s)) ≤ ∑ i ∈ bad, excess i := by
    calc
      _ = ∑ i ∈ bad, k*s := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
  have hsub : ∑ i ∈ bad, excess i ≤ ∑ i, excess i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnon i)
  have h := hb.trans (hsub.trans htotal)
  change (bad.card : ℝ)*k ≤ r
  exact le_of_mul_le_mul_right (by simpa [mul_assoc] using h) hs

/-- If every pair has at least 2(t+1) labels and total paired excess
above 2t is at most rs, then at most r/10 pairs exceed 2m+8s,
where m=t+s.  This is the manuscript's exact threshold. -/
theorem large_pair_count {I : Type*} [Fintype I]
    (M : I → ℕ) (r s : ℝ) (t : ℕ) (hs : 0 < s)
    (hsize : ∀ i, 2*(t+1) ≤ M i)
    (hbudget : (∑ i, ((M i : ℝ)-2*(t : ℝ))) ≤ r*s) :
    ((univ.filter (fun i => 2*((t:ℝ)+s)+8*s < (M i : ℝ))).card : ℝ)
      ≤ r/10 := by
  classical
  let excess (i : I) : ℝ := (M i : ℝ)-2*(t : ℝ)
  have hnon (i : I) : 0 ≤ excess i := by
    have : 2*((t:ℝ)+1) ≤ (M i : ℝ) := by exact_mod_cast hsize i
    dsimp [excess]
    linarith
  have hc := excess_count excess r s 10 hs (by norm_num) hnon hbudget
  have eq : univ.filter (fun i => 10*s < excess i) =
      univ.filter (fun i => 2*((t:ℝ)+s)+8*s < (M i : ℝ)) := by
    ext i
    simp [excess]
    constructor <;> intro hi <;> linarith
  rw [eq] at hc
  linarith

/-- Opposite accounting estimate for the grid existence argument:
at most r/4 colours exceed t+4s. -/
theorem large_colour_count {I : Type*} [Fintype I]
    (M : I → ℕ) (r s : ℝ) (t : ℕ) (hs : 0 < s)
    (hsize : ∀ i, t+1 ≤ M i)
    (hbudget : (∑ i, ((M i : ℝ)-(t : ℝ))) ≤ r*s) :
    ((univ.filter (fun i => (t:ℝ)+4*s < (M i : ℝ))).card : ℝ) ≤ r/4 := by
  classical
  let excess (i : I) : ℝ := (M i : ℝ)-(t : ℝ)
  have hnon (i : I) : 0 ≤ excess i := by
    have : (t:ℝ)+1 ≤ (M i : ℝ) := by exact_mod_cast hsize i
    dsimp [excess]
    linarith
  have hc := excess_count excess r s 4 hs (by norm_num) hnon hbudget
  have eq : univ.filter (fun i => 4*s < excess i) =
      univ.filter (fun i => (t:ℝ)+4*s < (M i : ℝ)) := by
    ext i
    simp [excess]
    constructor <;> intro hi <;> linarith
  rw [eq] at hc
  linarith

end
end Vale.CompanionSmall
