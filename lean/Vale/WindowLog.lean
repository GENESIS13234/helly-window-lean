import Vale.WindowUpper
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The colour-block proof from §8, separated into finite probability, colour-tree,
and deterministic stability statements. There is no independence assumption
between tests. The split probability can be proved by a second moment because
the number of tests is only logarithmic.
-/
open scoped BigOperators
open Finset
open Classical in
attribute [local instance] propDecidable
namespace Vale.WindowLog

/-- A full binary tree; a leaf stores its positive number of colours. -/
inductive Tree
  | leaf (colours : ℕ)
  | split (left right : Tree)
  deriving Repr

def Tree.colours : Tree → ℕ
  | .leaf c => c
  | .split l r => l.colours + r.colours

def Tree.leaves : Tree → ℕ
  | .leaf _ => 1
  | .split l r => l.leaves + r.leaves

def Tree.nodes : Tree → ℕ
  | .leaf _ => 1
  | .split l r => l.nodes + r.nodes + 1

theorem Tree.nodes_eq (T : Tree) : T.nodes + 1 = 2 * T.leaves := by
  induction T with
  | leaf c => rfl
  | split l r hl hr => simp only [Tree.nodes, Tree.leaves]; omega

/-- Includes the lower and upper size ratio on every edge, not only terminal sizes. -/
def Tree.Balanced (b : ℕ) : Tree → Prop
  | .leaf l => b ≤ l ∧ l < 2*b
  | .split l r =>
      l.Balanced b ∧ r.Balanced b ∧
      (l.colours + r.colours ≤ 3 * l.colours ∧ 3*l.colours ≤ 2*(l.colours+r.colours)) ∧
      (l.colours + r.colours ≤ 3 * r.colours ∧ 3*r.colours ≤ 2*(l.colours+r.colours))

theorem balancedTree (b : ℕ) (hb : 0 < b) (c : ℕ) (hc : b ≤ c) :
    ∃ T : Tree, T.colours = c ∧ T.Balanced b := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases h : c < 2*b
    · exact ⟨.leaf c, rfl, hc, h⟩
    · obtain ⟨l, hl, hbl⟩ := ih (c/2) (by omega) (by omega)
      obtain ⟨r, hr, hbr⟩ := ih (c-c/2) (by omega) (by omega)
      refine ⟨.split l r, ?_, hbl, hbr, ?_, ?_⟩
      · simp only [Tree.colours, hl, hr]; omega
      · rw [hl, hr]; omega
      · rw [hl, hr]; omega

theorem Tree.leaf_budget {T : Tree} {b : ℕ} (hb : T.Balanced b) :
    b * T.leaves ≤ T.colours := by
  induction T with
  | leaf l => simpa [Tree.leaves, Tree.colours] using hb.1
  | split l r hl hr =>
    simpa [Tree.leaves, Tree.colours, Nat.mul_add] using Nat.add_le_add (hl hb.1) (hr hb.2.1)

/-- The 1/2 probability estimate is a weighted Markov argument on the SUM
of squared errors. In particular, there is no denominator for a probability-zero
parent allocation and no separate union bound for the complementary child. -/
theorem good_half_of_energy {Ω : Type*} [Fintype Ω] (w E : Ω → ℝ) (M : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (hE : ∀ x, 0 ≤ E x)
    (hM : 0 < M) (havg : ∑ x, w x * E x ≤ M) :
    1/2 ≤ ∑ x, if E x ≤ 2*M then w x else 0 := by
  classical
  have point (x : Ω) : (2*M)*(w x - (if E x ≤ 2*M then w x else 0)) ≤ w x*E x := by
    split_ifs with hx
    · simp [mul_nonneg (hw x) (hE x)]
    · simp only [sub_zero]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_not_ge hx) (hw x)
  have H := Finset.sum_le_sum (s := (univ : Finset Ω)) (fun x _ => point x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1] at H
  nlinarith only [H.trans havg, hM]

/-- Test-family second moments imply a genuine simultaneous success event
of conditional mass at least one half. Zero parent mass is handled separately. -/
theorem simultaneous_split {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (err : Ω → I → ℝ) (N : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hN : 0 < (Fintype.card I : ℝ)*N)
    (hmom : ∀ i, ∑ x, w x * (err x i)^2 ≤ N) :
    1/2 ≤ ∑ x, if ∀ i, |err x i| ≤ Real.sqrt (2 * ((Fintype.card I : ℝ)*N))
                     then w x else 0 := by
  classical
  let E (x : Ω) := ∑ i, (err x i)^2
  have avg : ∑ x, w x * E x ≤ (Fintype.card I : ℝ)*N := by
    simp only [E, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => hmom i)
  refine (good_half_of_energy w E _ hw h1 (fun _ => Finset.sum_nonneg
    (fun _ _ => sq_nonneg _)) hN avg).trans (Finset.sum_le_sum fun x _ => ?_)
  split_ifs with he ht ht
  · exact le_rfl
  · exfalso
    apply ht
    intro i
    have hs : (err x i)^2 ≤ E x := Finset.single_le_sum (fun j _ => sq_nonneg (err x j))
      (Finset.mem_univ i)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hs.trans he)
  · exact hw x
  · exact le_rfl

/-- A deterministic single-edge invariant, expressed in count units.
The constant 20 is absolute; it does not depend on any tree level. -/
theorem deviation_step {d j A μ X Y : ℝ}
    (hd₁ : 1/3 ≤ d) (hd₂ : d ≤ 2/3) (hj : 0 ≤ j) (hA : 0 ≤ A)
    (old : |X - j*μ| ≤ 20*A*Real.sqrt j)
    (localErr : |Y - d*X| ≤ 2*A*Real.sqrt j) :
    |Y - (d*j)*μ| ≤ 20*A*Real.sqrt (d*j) := by
  have hd : 0 ≤ d := by linarith
  have hs : d + 1/10 ≤ Real.sqrt d := by
    have hprod := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hd₂)
    have hsq := Real.sq_sqrt hd
    have hpos := Real.sqrt_nonneg d
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < d + 1/10 + Real.sqrt d by linarith)]
  calc
    |Y - (d*j)*μ| = |(Y-d*X) + d*(X-j*μ)| := by ring_nf
    _ ≤ |Y-d*X| + |d*(X-j*μ)| := abs_add_le _ _
    _ = |Y-d*X| + d*|X-j*μ| := by rw [abs_mul, abs_of_nonneg hd]
    _ ≤ 2*A*Real.sqrt j + d*(20*A*Real.sqrt j) :=
      add_le_add localErr (mul_le_mul_of_nonneg_left old hd)
    _ = (20*A*Real.sqrt j) * (d + 1/10) := by ring
    _ ≤ (20*A*Real.sqrt j) * Real.sqrt d :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 20*A*Real.sqrt (d*j) := by rw [Real.sqrt_mul hd]; ring

/-- When 400 mK ≤ b, every permissible node has count error ≤ l, and each
terminal per-colour mean is within one of its target. This also bounds the
child's parent population by 2ml when applied to the full-set test. -/
theorem unit_mean_error {l A μ X : ℝ} (hl : 0 < l) (hA : 0 ≤ A)
    (hbig : 400 * A^2 ≤ l) (err : |X-l*μ| ≤ 20*A*Real.sqrt l) :
    |X/l-μ| ≤ 1 ∧ |X-l*μ| ≤ l := by
  have hs : 20*A ≤ Real.sqrt l := by
    nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg l,
      sq_nonneg (20*A - Real.sqrt l)]
  have hb : |X-l*μ| ≤ l := calc
    _ ≤ _ := err
    _ ≤ Real.sqrt l * Real.sqrt l := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg l)
    _ = l := Real.mul_self_sqrt hl.le
  refine ⟨?_, hb⟩
  rw [show X/l-μ = (X-l*μ)/l by field_simp, abs_div, abs_of_pos hl,
    div_le_iff₀ hl, one_mul]
  exact hb

/-- The conditional child masses multiply only within an exact split-law
mixture. Neither a split nor its two child success events is assumed
independent unconditionally. -/
theorem glue {Ω : Type*} [Fintype Ω] (w L R : Ω → ℝ) (good : Ω → Prop)
    [DecidablePred good] {a b : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hL : ∀ x, 0 ≤ L x) (hR : ∀ x, 0 ≤ R x)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (mg : 1/2 ≤ ∑ x, if good x then w x else 0)
    (left : ∀ x, good x → a ≤ L x) (right : ∀ x, good x → b ≤ R x) :
    (1/2)*a*b ≤ ∑ x, w x * (L x*R x) := by
  calc
    (1/2)*a*b ≤ (∑ x, if good x then w x else 0)*(a*b) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right mg (mul_nonneg ha hb)
    _ = _ := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      by_cases hx : good x
      · simp only [if_pos hx]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (left x hx) (right x hx) hb (hL x)) (hw x)
      · simp only [if_neg hx, zero_mul]
        exact mul_nonneg (hw x) (mul_nonneg (hL x) (hR x))

/-- A finite binary tree calculation for arbitrary per-node state spaces.
For each good parent, it suffices that a half-mass set of allocations produces
good child states.  The kernels and state transitions may depend on the parent. -/
theorem tree_mass {S Ω : Type*} [Fintype Ω]
    (P : Tree → S → ℝ) (I : Tree → S → Prop)
    (w : Tree → Tree → S → Ω → ℝ) (u v : Tree → Tree → S → Ω → S)
    (Pnon : ∀ T s, 0 ≤ P T s)
    (leaf : ∀ k s, I (.leaf k) s → 1/2 ≤ P (.leaf k) s)
    (non : ∀ l r s x, 0 ≤ w l r s x)
    (mass : ∀ l r s, I (.split l r) s →
      (1/2 : ℝ) ≤ ∑ x, if I l (u l r s x) ∧ I r (v l r s x) then w l r s x else 0)
    (combine : ∀ l r s, I (.split l r) s →
      (∑ x, w l r s x * (P l (u l r s x)*P r (v l r s x))) ≤ P (.split l r) s)
    (T : Tree) (s : S) (hs : I T s) :
    (1/2 : ℝ)^T.nodes ≤ P T s := by
  classical
  induction T generalizing s with
  | leaf k => simpa [Tree.nodes] using leaf k s hs
  | split l r il ir =>
    simp only [Tree.nodes, pow_succ, pow_add]
    rw [show (1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes*(1/2:ℝ) =
      (1/2:ℝ)*(1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes by ring]
    exact (glue (w l r s) (fun x => P l (u l r s x)) (fun x => P r (v l r s x))
      (fun x => I l (u l r s x) ∧ I r (v l r s x)) (non l r s)
      (fun _ => Pnon _ _) (fun _ => Pnon _ _) (by positivity) (by positivity)
      (mass l r s hs) (fun _ h => il _ h.1) (fun _ h => ir _ h.2)).trans (combine l r s hs)

/-- The ordinary additive tail suffices once its bound is at most 1/2. -/
theorem small_failure {p x : ℝ} (hx : 0 ≤ x) (pf : 1-p ≤ x) (small : x ≤ 1/2) :
    0 < p ∧ -Real.log p ≤ 2*x := by
  have hp : 0 < p := by linarith
  refine ⟨hp, ?_⟩
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have h1 : p⁻¹ - 1 ≤ 2*x := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg hx (show 0 ≤ p-1/2 by linarith)]
  linarith

/-- Bernoulli split on every label, with no restriction that the split be
exactly half. This is a product weight on the *actual finite assignments*. -/
noncomputable def coin (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p
noncomputable def zcoin (p : ℝ) (x : Bool) : ℝ := (if x then 1 else 0) - p
noncomputable def iid {D : Type*} [Fintype D] (p : ℝ) (x : D → Bool) : ℝ :=
  ∏ j, coin p (x j)

theorem iid_factor {D : Type*} [Fintype D] [DecidableEq D] (p : ℝ) (f : D → Bool → ℝ) :
    (∑ x : D → Bool, iid p x * ∏ j, f j (x j)) =
    ∏ j, ∑ y : Bool, coin p y * f j y := by
  classical
  simp_rw [iid, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (j : D) (y : Bool) => coin p y * f j y)).symm

theorem iid_total {D : Type*} [Fintype D] [DecidableEq D] (p : ℝ) :
    (∑ x : D → Bool, iid p x) = 1 := by
  simpa [Fintype.sum_bool, coin] using iid_factor (D := D) p (fun _ _ => 1)

noncomputable def atSite {D : Type*} [DecidableEq D] (i : D) (f : Bool → ℝ)
    (j : D) (y : Bool) : ℝ := if j=i then f y else 1

theorem prod_atSite {D : Type*} [Fintype D] [DecidableEq D] (i : D) (f : Bool → ℝ)
    (x : D → Bool) : (∏ j, atSite i f j (x j)) = f (x i) := by simp [atSite]

/-- Exact pair moments of two centred split indicators, including diagonal terms. -/
theorem iid_pair {D : Type*} [Fintype D] [DecidableEq D] (p : ℝ) (i k : D) :
    (∑ x : D → Bool, iid p x * (zcoin p (x i) * zcoin p (x k))) =
      (if i=k then p*(1-p) else 0) := by
  classical
  let f (j : D) (y : Bool) := atSite i (zcoin p) j y * atSite k (zcoin p) j y
  have row (x : D → Bool) : (∏ j, f j (x j)) = zcoin p (x i)*zcoin p (x k) := by
    simp only [f, prod_mul_distrib, prod_atSite]
  have factor := iid_factor p f
  simp_rw [row] at factor
  rw [factor]
  by_cases eq : i=k
  · subst k
    have coord (j : D) : (∑ y : Bool, coin p y * f j y) =
        (if j=i then p*(1-p) else 1) := by
      by_cases he : j=i <;> simp [he, Fintype.sum_bool, f, atSite, coin, zcoin] <;> ring
    simp_rw [coord]
    simp
  · rw [if_neg eq]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Fintype.sum_bool, f, atSite, coin, zcoin, eq]
    <;> ring

/-- Variance of any fixed test's split count, under the explicit finite product law. -/
theorem iid_test_variance {D : Type*} [Fintype D] [DecidableEq D]
    (p : ℝ) (T : Finset D) :
    (∑ x : D → Bool, iid p x * (∑ i ∈ T, zcoin p (x i))^2) =
    (T.card : ℝ)*(p*(1-p)) := by
  classical
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ T, ∑ k ∈ T, ∑ x : D → Bool, iid p x * (zcoin p (x i)*zcoin p (x k)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [iid_pair]
      simp

/-- The small-probability argument's split condition, on a concrete finite
independent allocation, with all test subsets arbitrary and allowed to overlap. -/
theorem iid_simultaneous_split {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I]
    [Nonempty I] [Nonempty D] (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (T : I → Finset D) :
    1/2 ≤ ∑ x : D → Bool, if ∀ i,
      |∑ j ∈ T i, zcoin p (x j)| ≤ Real.sqrt (2*((Fintype.card I : ℝ)*Fintype.card D))
      then iid p x else 0 := by
  classical
  apply simultaneous_split (w := iid p) (err := fun x i => ∑ j ∈ T i, zcoin p (x j))
    (N := Fintype.card D)
  · intro x
    apply Finset.prod_nonneg
    intro j _
    cases h : x j <;> simp [coin, h, hp, hp1]
  · exact iid_total (D := D) p
  · positivity
  · intro i
    rw [iid_test_variance]
    calc
      _ ≤ (T i).card * (1 : ℝ) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg p]) (by positivity)
      _ ≤ (Fintype.card D : ℝ) := by
        rw [mul_one]; exact_mod_cast (T i).card_le_univ


/-- Product measures on finite words commute with a letterwise map.
All probabilities here are ordinary finite real sums. -/
theorem word_map {D V C : Type*} [Fintype D] [DecidableEq D] [Fintype V]
    [Fintype C] [DecidableEq C] (f : V → C) (w : V → ℝ) (q : C → ℝ)
    (h : ∀ c, (∑ v, if f v = c then w v else 0) = q c)
    (G : (D → C) → ℝ) :
    (∑ x : D → V, (∏ j, w (x j))*G (f ∘ x)) =
      ∑ y : D → C, (∏ j, q (y j))*G y := by
  classical
  have atom (y : D → C) : (∑ x : D → V, if f ∘ x = y then ∏ j, w (x j) else 0) =
        ∏ j, q (y j) := by
    calc
      _ = ∑ x : D → V, ∏ j, if f (x j) = y j then w (x j) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.prod_ite_zero]
        simp [funext_iff, Function.comp_def]
      _ = _ := by
        rw [← Fintype.prod_sum (fun j : D => fun v : V => if f v=y j then w v else 0)]
        simp_rw [h]
  calc
    _ = ∑ x : D → V, ∑ y : D → C,
        (if f ∘ x = y then (∏ j, w (x j)) else 0)*G y := by
          apply Finset.sum_congr rfl; intro x _; simp [ite_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, atom]

noncomputable def uniformAvg {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  (∑ v, f v)/(Fintype.card V : ℝ)

def chooseColour {L R : Type*} (v : Bool × (L × R)) : L ⊕ R :=
  if v.1 then Sum.inl v.2.1 else Sum.inr v.2.2

/-- Before imposing any good event the split law gives EXACTLY uniform colours.
The two auxiliary colours per label are unused when the other side is chosen. -/
theorem split_letter {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    [Nonempty L] [Nonempty R] (c : L ⊕ R) :
    (∑ v : Bool × (L × R), if chooseColour v = c then
      coin ((Fintype.card L : ℝ)/(Fintype.card L + Fintype.card R)) v.1 /
          ((Fintype.card L : ℝ) * Fintype.card R) else 0) =
    ((Fintype.card L : ℝ)+Fintype.card R)⁻¹ := by
  classical
  cases c <;>
    simp [Fintype.sum_prod_type, chooseColour, coin, Finset.sum_ite_irrel, apply_ite]
    <;> field_simp <;> ring

/-- Exact binary decomposition of a uniform colouring into one independent
biased coin per label and two independent uniform child colourings. -/
theorem split_law {D L R : Type*} [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
    (G : (D → L ⊕ R) → ℝ) :
    uniformAvg G = ∑ s : D → Bool,
      iid ((Fintype.card L : ℝ)/(Fintype.card L + Fintype.card R)) s *
      uniformAvg (fun u : D → L => uniformAvg (fun v : D → R =>
          G (fun j => if s j then Sum.inl (u j) else Sum.inr (v j)))) := by
  classical
  let p := (Fintype.card L : ℝ)/(Fintype.card L+Fintype.card R)
  let W := fun v : Bool × (L × R) => coin p v.1 / ((Fintype.card L : ℝ)*Fintype.card R)
  let e := (Equiv.arrowProdEquivProdArrow D (fun _ => Bool) (fun _ => L × R)).trans
      (Equiv.prodCongr (Equiv.refl (D → Bool))
        (Equiv.arrowProdEquivProdArrow D (fun _ => L) (fun _ => R)))
  have h := word_map (D := D) chooseColour W (fun _ => ((Fintype.card L : ℝ)+Fintype.card R)⁻¹)
    (split_letter (L := L) (R := R)) G
  have H : (∑ x : D → Bool × (L × R), (∏ j, W (x j))*G (chooseColour ∘ x)) =
      ∑ s : D → Bool, iid p s * uniformAvg (fun u : D → L => uniformAvg (fun v : D → R =>
          G (fun j => if s j then Sum.inl (u j) else Sum.inr (v j)))) := by
    rw [← e.symm.sum_comp (fun x => (∏ j, W (x j))*G (chooseColour ∘ x)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_prod_type]
    change (∑ u : D → L, ∑ v : D → R, (∏ j, coin p (s j) /
      ((Fintype.card L : ℝ)*Fintype.card R))*
      G (fun j => if s j then Sum.inl (u j) else Sum.inr (v j))) = _
    simp only [uniformAvg, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
      prod_const, card_univ, mul_pow, iid, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    simp only [Finset.prod_mul_distrib, Finset.prod_const, card_univ, mul_pow, inv_pow]
    ring
  rw [← H, h]
  simp [uniformAvg, Fintype.card_fun, Fintype.card_sum, div_eq_mul_inv,
    inv_pow, Finset.sum_mul, mul_comm]
  rw [← Finset.sum_mul, mul_comm]

/-- The full-set size bound used before drawing any step; this is not an
assumption on the success event. -/
theorem population_bound {l m A N : ℝ} (hl : 0 < l) (hm : 1 ≤ m)
    (hA : 0 ≤ A) (hb : 400*A^2 ≤ l) (full : |N-l*m| ≤ 20*A*Real.sqrt l) :
    N ≤ 2*m*l := by
  have H := (unit_mean_error hl hA hb full).2
  have h := (abs_le.mp H).2
  nlinarith [mul_le_mul_of_nonneg_right hm hl.le]

/-- The two complementary split deviations are identical. -/
theorem count_errors {D : Type*} [DecidableEq D] (s : D → Bool) (T : Finset D) (p : ℝ) :
     (∑ j ∈ T, zcoin p (s j)) = ((T.filter (fun j => s j = true)).card : ℝ) - (T.card : ℝ)*p ∧
     (∑ j ∈ T, zcoin p (s j)) = -(((T.filter (fun j => s j = false)).card : ℝ) - (T.card : ℝ)*(1-p)) := by
  classical
  have a : (∑ j ∈ T, zcoin p (s j)) = ((T.filter (fun j => s j = true)).card : ℝ)-(T.card : ℝ)*p := by
    simp [zcoin, Finset.sum_sub_distrib]
  refine ⟨a, ?_⟩
  rw [a]
  have ct := T.card_filter_add_card_filter_not (fun j => s j = true)
  simp only [Bool.not_eq_true] at ct
  have eq : ((T.filter (fun j => s j = true)).card : ℝ) +
      ((T.filter (fun j => s j = false)).card : ℝ) = (T.card : ℝ) := by exact_mod_cast ct
  linarith

/-- Arithmetic end of the binary construction, with its actual number of
splits and leaves. This version also certifies strictly positive success. -/
theorem large_block_log {b : ℕ} {T : Tree} (ht : T.Balanced b) (hb : 0 < b)
    {p : ℝ} (hp : (1/2:ℝ)^T.nodes ≤ p) :
    0 < p ∧ -Real.log p ≤ 2*Real.log 2*(T.colours:ℝ)/b := by
  have pos : 0 < (1/2:ℝ)^T.nodes := by positivity
  refine ⟨pos.trans_le hp, ?_⟩
  have hlog := Real.log_le_log pos hp
  rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), Real.log_one, zero_sub] at hlog
  have hnum : (T.nodes:ℝ)*(b:ℝ) ≤ 2*(T.colours:ℝ) := by
    have eq : (T.nodes:ℝ)+1=2*(T.leaves:ℝ) := by exact_mod_cast T.nodes_eq
    have leaf : (b:ℝ)*T.leaves ≤ T.colours := by exact_mod_cast Tree.leaf_budget ht
    nlinarith only [leaf, mul_nonneg (show 0 ≤ (b:ℝ) by positivity)
      (show 0 ≤ 2*(T.leaves:ℝ) - T.nodes by linarith)]
  apply le_trans (b := (T.nodes:ℝ)*Real.log 2) (by linarith)
  rw [le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_right hnum (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

noncomputable def Sat {D I C : Type*} [DecidableEq C] (T : I → Finset D) (k : I → ℕ)
    (x : D → C) : Prop := ∀ i c, k i < ((T i).filter (fun j => x j = c)).card

noncomputable def satMass {D I : Type*} [Fintype D] [DecidableEq D] (C : Type*) [Fintype C]
    [DecidableEq C] (T : I → Finset D) (k : I → ℕ) : ℝ :=
  uniformAvg (fun x : D → C => if Sat T k x then 1 else 0)

theorem satMass_nonneg {D I C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    (T : I → Finset D) (k : I → ℕ) : 0 ≤ satMass C T k := by
  unfold satMass uniformAvg; positivity

theorem satMass_congr {D I C V : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (e : C ≃ V) (T : I → Finset D) (k : I → ℕ) :
    satMass C T k = satMass V T k := by
  classical
  let E := (Equiv.refl D).arrowCongr e
  have sat (x : D → C) : Sat T k (E x) ↔ Sat T k x := by
    constructor
    · intro h i c
      simpa [E, Equiv.arrowCongr, Function.comp_def] using h i (e c)
    · intro h i v
      obtain ⟨c,rfl⟩ := e.surjective v
      simpa [E, Equiv.arrowCongr, Function.comp_def] using h i c
  unfold satMass uniformAvg
  rw [← Fintype.card_congr E, ← E.sum_comp (fun x => if Sat T k x then (1:ℝ) else 0)]
  simp_rw [sat]

def part {D I : Type*} (T : I → Finset D) (s : D → Bool) (v : Bool) (i : I) : Finset D :=
  (T i).filter (fun j => s j = v)

theorem Sat.join {D I L R : Type*} [DecidableEq L] [DecidableEq R]
    (T : I → Finset D) (k : I → ℕ) (s : D → Bool) (u : D → L) (v : D → R) :
    Sat T k (fun j => if s j then Sum.inl (u j) else Sum.inr (v j)) ↔
    Sat (part T s true) k u ∧ Sat (part T s false) k v := by
  have left (i : I) (a : L) : ((T i).filter (fun j =>
      (if s j then Sum.inl (u j) else Sum.inr (v j)) = Sum.inl a)) =
      ((part T s true i).filter (fun j => u j = a)) := by
    ext j; cases h : s j <;> simp [part,h]
  have right (i : I) (a : R) : ((T i).filter (fun j =>
      (if s j then Sum.inl (u j) else Sum.inr (v j)) = Sum.inr a)) =
      ((part T s false i).filter (fun j => v j = a)) := by
    ext j; cases h : s j <;> simp [part,h]
  constructor
  · intro h
    exact ⟨fun i a => (left i a) ▸ h i (.inl a), fun i a => (right i a) ▸ h i (.inr a)⟩
  · intro h i c
    cases c with
    | inl a => simpa only [left] using h.1 i a
    | inr a => simpa only [right] using h.2 i a

theorem avg_mul {U V : Type*} [Fintype U] [Fintype V] (a : U → ℝ) (b : V → ℝ) :
    (uniformAvg fun u => uniformAvg fun v => a u * b v) = uniformAvg a * uniformAvg b := by
  unfold uniformAvg
  simp_rw [← Finset.mul_sum, mul_div_assoc, ← Finset.sum_mul]
  ring

/-- Exact success recursion for the actual fixed tests (not an assumed
conditional-success identity). The child tests are the restricted label sets. -/
theorem satMass_split {D I : Type*} [Fintype D] [DecidableEq D] (l r : ℕ)
    (hl : 0 < l) (hr : 0 < r) (T : I → Finset D) (k : I → ℕ) :
    satMass (Fin (l+r)) T k =
      ∑ s : D → Bool, iid ((l:ℝ)/(l+r)) s *
        (satMass (Fin l) (part T s true) k * satMass (Fin r) (part T s false) k) := by
  classical
  letI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  rw [← satMass_congr finSumFinEquiv T k]
  change uniformAvg _ = _
  rw [split_law]
  simp only [Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  change (uniformAvg (fun u : D → Fin l => uniformAvg (fun v : D → Fin r =>
    if Sat T k (fun j => if s j then Sum.inl (u j) else Sum.inr (v j)) then (1:ℝ) else 0))) = _
  simp_rw [Sat.join, show ∀ P Q : Prop, (if P ∧ Q then (1:ℝ) else 0) =
    (if P then 1 else 0)*(if Q then 1 else 0) by intro P Q; by_cases h : P <;> simp [h]]
  exact avg_mul _ _

/-- Restricted tests only need their own populations, not the original
total number of labels. Zero population is harmless. -/
theorem split_noise {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [Nonempty I]
    (T : I → Finset D) (p m j : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : 0 < m) (hj : 0 < j) (hN : ∀ i, ((T i).card:ℝ) ≤ 2*m*j) :
    (1/2:ℝ) ≤ ∑ s : D → Bool, if ∀ i, |∑ a ∈ T i, zcoin p (s a)| ≤
      2*Real.sqrt (m*Fintype.card I)*Real.sqrt j then iid p s else 0 := by
  classical
  have heq : Real.sqrt (2*((Fintype.card I:ℝ)*(2*m*j))) =
      2*Real.sqrt (m*Fintype.card I)*Real.sqrt j := by
    rw [show 2*((Fintype.card I:ℝ)*(2*m*j)) = 4*(m*Fintype.card I)*j by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (4:ℝ)*(m*Fintype.card I)),
      Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
    rw [show Real.sqrt 4 = 2 by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (4:ℝ)), Real.sqrt_nonneg 4]]
  rw [← heq]
  apply simultaneous_split (w := iid p) (err := fun s i => ∑ a ∈ T i, zcoin p (s a))
    (N := 2*m*j)
  · intro x
    exact Finset.prod_nonneg (fun j _ => by cases h : x j <;> simp [coin, hp, hp1])
  · exact iid_total (D := D) p
  · positivity
  · intro i
    rw [iid_test_variance]
    calc
      _ ≤ (T i).card * (1 : ℝ) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg p]) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact hN i


/-- Count accuracy passed to the children of a rounded split. This includes
the full-set test if it was in the fixed family at the root. -/
theorem split_stable {D I : Type*} [Fintype I] (T : I → Finset D) (s : D → Bool)
    (μ : I → ℝ) (A j l r : ℝ) (hj : 0 < j) (hl : j/3 ≤ l) (hul : l ≤ 2*j/3)
    (hr : j/3 ≤ r) (hur : r ≤ 2*j/3) (hsum : l+r=j) (hA : 0 ≤ A)
    (old : ∀ i, |((T i).card:ℝ)-j*μ i| ≤ 20*A*Real.sqrt j)
    (noise : ∀ i, |∑ a ∈ T i, zcoin (l/j) (s a)| ≤ 2*A*Real.sqrt j) :
    (∀ i, |((part T s true i).card:ℝ)-l*μ i| ≤ 20*A*Real.sqrt l) ∧
    (∀ i, |((part T s false i).card:ℝ)-r*μ i| ≤ 20*A*Real.sqrt r) := by
  classical
  have frac (q : ℝ) (lo : j/3 ≤ q) (hi : q ≤ 2*j/3) : 1/3 ≤ q/j ∧ q/j ≤ 2/3 :=
    ⟨(le_div_iff₀ hj).mpr (by linarith), (div_le_iff₀ hj).mpr (by linarith)⟩
  have lq := frac l hl hul
  have rq := frac r hr hur
  have rq' : 1-l/j = r/j := by field_simp; linarith
  constructor
  · intro i
    have er := noise i
    rw [(count_errors s (T i) (l/j)).1, mul_comm (↑(T i).card : ℝ)] at er
    simpa [part, div_mul_cancel₀ _ hj.ne'] using
      (deviation_step lq.1 lq.2 hj.le hA (old i) er)
  · intro i
    have er := noise i
    rw [(count_errors s (T i) (l/j)).2, abs_neg, rq', mul_comm (↑(T i).card : ℝ)] at er
    simpa [part, div_mul_cancel₀ _ hj.ne'] using
      (deviation_step rq.1 rq.2 hj.le hA (old i) er)

theorem Tree.colours_ge {b : ℕ} {T : Tree} (ht : T.Balanced b) : b ≤ T.colours := by
  induction T with
  | leaf k => exact ht.1
  | split l r il ir => exact (il ht.1).trans (Nat.le_add_right _ _)

/-- Full all-level induction on the actual colouring law. The only per-leaf
interface is stated at sizes [b,2b), where union bounds suffice. -/
theorem fixed_tests_branch {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I]
    (i₀ : I) (μ : I → ℝ) (k : I → ℕ) {b : ℕ} {m : ℝ}
    (hμ : μ i₀ = m) (hm : 1 ≤ m) (hb : 0 < b)
    (hbig : 400*(m*Fintype.card I) ≤ b)
    (terminal : ∀ (l : ℕ), b ≤ l → l < 2*b → ∀ T : I → Finset D,
      (∀ i, |((T i).card:ℝ)/(l:ℝ)-μ i| ≤ 1) → (1/2:ℝ) ≤ satMass (Fin l) T k)
    (tree : Tree) (balanced : tree.Balanced b) (T : I → Finset D)
    (contain : ∀ i, T i ⊆ T i₀)
    (errs : ∀ i, |((T i).card:ℝ) - tree.colours*μ i| ≤
        20*Real.sqrt (m*Fintype.card I)*Real.sqrt tree.colours) :
    (1/2:ℝ)^tree.nodes ≤ satMass (Fin tree.colours) T k := by
  classical
  letI : Nonempty I := ⟨i₀⟩
  let A := Real.sqrt (m*Fintype.card I)
  have hmp : 0 < m := by linarith
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hba : 400*A^2 ≤ b := by simpa only [A, Real.sq_sqrt (show 0≤m*Fintype.card I by positivity)] using hbig
  induction tree generalizing T with
  | leaf l =>
    have hl : (0:ℝ)<l := by exact_mod_cast hb.trans_le balanced.1
    have hbl : 400*A^2 ≤ l := hba.trans (Nat.cast_le.mpr balanced.1)
    change (1/2:ℝ)^1 ≤ satMass (Fin l) T k
    rw [pow_one]
    exact terminal l balanced.1 balanced.2 T
      (fun i => (unit_mean_error hl hA hbl (errs i)).1)
  | split l r il ir =>
    let n := l.colours+r.colours
    let p := (l.colours:ℝ)/(n:ℝ)
    have hL : 0 < l.colours := hb.trans_le (Tree.colours_ge balanced.1)
    have hR : 0 < r.colours := hb.trans_le (Tree.colours_ge balanced.2.1)
    have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [n]; omega)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := by
      apply (div_le_iff₀ hn).mpr; dsimp [n]; push_cast; linarith
    have hs : 400*A^2 ≤ (n:ℝ) := hba.trans (Nat.cast_le.mpr (Tree.colours_ge balanced))
    have pop : ((T i₀).card:ℝ) ≤ 2*m*n := by
      apply population_bound hn hm hA hs
      rw [← hμ]; exact errs i₀
    let Good (s : D → Bool) := ∀ i, |∑ a ∈ T i, zcoin p (s a)| ≤ 2*A*Real.sqrt n
    have wg : 1/2 ≤ ∑ s : D → Bool, if Good s then iid p s else 0 :=
      split_noise T p m n hp hp1 hmp hn (fun i => (Nat.cast_le.mpr
        (Finset.card_le_card (contain i))).trans pop)
    have rel := balanced.2.2
    have bounds (q : ℕ) (low : n ≤ 3*q) (hi : 3*q ≤ 2*n) :
        (n:ℝ)/3 ≤ q ∧ (q:ℝ) ≤ 2*n/3 := by
      have lo' : (n:ℝ) ≤ 3*q := by exact_mod_cast low
      have hi' : 3*(q:ℝ) ≤ 2*n := by exact_mod_cast hi
      constructor <;> linarith
    have ll := bounds _ rel.1.1 rel.1.2
    have rr := bounds _ rel.2.1 rel.2.2
    have stable (s : D → Bool) (g : Good s) := split_stable T s μ A n l.colours r.colours
      hn ll.1 ll.2 rr.1 rr.2 (by simp [n]) hA errs g
    have cont (s : D → Bool) (v : Bool) (i : I) : part T s v i ⊆ part T s v i₀ :=
      Finset.filter_subset_filter _ (contain i)
    change (1/2:ℝ)^(l.nodes+r.nodes+1) ≤ satMass (Fin (l.colours+r.colours)) T k
    simp only [pow_succ, pow_add]
    rw [satMass_split _ _ hL hR T k]
    rw [show (1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes*(1/2:ℝ) =
      (1/2:ℝ)*(1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes by ring]
    have gl := glue (iid p)
      (fun s => satMass (Fin l.colours) (part T s true) k)
      (fun s => satMass (Fin r.colours) (part T s false) k) Good
      (fun s => Finset.prod_nonneg (fun j _ => by cases h : s j <;> simp [coin, hp,hp1]))
      (fun _ => satMass_nonneg _ _) (fun _ => satMass_nonneg _ _)
      (show 0 ≤ (1/2:ℝ)^l.nodes by positivity) (show 0 ≤ (1/2:ℝ)^r.nodes by positivity) wg
      (fun s g => il balanced.1 _ (cont s true) (stable s g).1)
      (fun s g => ir balanced.2.1 _ (cont s false) (stable s g).2)
    simpa only [p,n,Nat.cast_add] using gl

/-- The additive union estimate on a terminal block is calculated from
the word counts; no independence across tests or colours is used. -/
theorem terminal_union {n l : ℕ} {I : Type*} [Fintype I]
    (T : I → Finset (Fin n)) (k : I → ℕ) (hl : 0 < l) (m : ℝ) (hm : 1 ≤ m)
    (μ : I → ℝ) (muCap : ∀ i, μ i ≤ m)
    (close : ∀ i, |((T i).card:ℝ)/(l:ℝ)-μ i| ≤ 1) :
    1 - satMass (Fin l) T k ≤ (l:ℝ) * ∑ i, (m+1)^(k i)*Real.exp (2-μ i) := by
  classical
  let G : Finset (Fin n → Fin l) := univ.filter (Sat T k)
  let F (i : I) (a : Fin l) := Vale.WindowUpper.deficient (T i) a (k i)
  let B := univ.biUnion (fun i => univ.biUnion (F i))
  have comp : B = Gᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,_,hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨a,_,hw⟩ := Finset.mem_biUnion.mp hw
      have hlow : Vale.WindowUpper.hits (T i) a w ≤ k i := (Finset.mem_filter.mp hw).2
      exact Finset.mem_compl.mpr (fun hg => (not_lt_of_ge hlow) ((Finset.mem_filter.mp hg).2 i a))
    · intro hw
      have hs : ¬Sat T k w := fun h => Finset.mem_compl.mp hw
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp only [Sat, not_forall, not_lt] at hs
      obtain ⟨i,a,h⟩ := hs
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩⟩
  have gm : satMass (Fin l) T k = Vale.WindowUpper.mass G := by
    simp [satMass, uniformAvg, G, Vale.WindowUpper.mass]
  have one : 1 - satMass (Fin l) T k = Vale.WindowUpper.mass B := by
    rw [gm, comp, Vale.WindowUpper.mass, Vale.WindowUpper.mass]
    have h : (Gᶜ.card:ℝ) + G.card = (l:ℝ)^n := by
      exact_mod_cast (by simpa using G.card_compl_add_card : Gᶜ.card+G.card = l^n)
    have hp : (0:ℝ)<(l:ℝ)^n := pow_pos (Nat.cast_pos.mpr hl) _
    field_simp
    linarith
  rw [one]
  have single (i : I) (a : Fin l) : Vale.WindowUpper.mass (F i a) ≤
      (m+1)^(k i)*Real.exp (2-μ i) := by
    have hb := abs_le.mp (close i)
    have up := muCap i
    refine (Vale.WindowUpper.occupancyTail _ _ _ hl (m+1) (by linarith) (by linarith)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    exact Real.exp_le_exp.mpr (by linarith)
  refine (Vale.WindowUpper.massBiUnion _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ a : Fin l, Vale.WindowUpper.mass (F i a) :=
      Finset.sum_le_sum (fun i _ => Vale.WindowUpper.massBiUnion _ _)
    _ ≤ ∑ i, ∑ _ : Fin l, (m+1)^(k i)*Real.exp (2-μ i) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => single i a))
    _ = _ := by simp [Finset.mul_sum]

/-- Composable version of the complete finite rare-success construction.
The inputs are deterministic: a family of indexed tests, a budget for each,
and two numerical inequalities on its total size and exponential cost.
No estimate of the probability of their success is assumed. -/
theorem fixed_tests_log {n r b : ℕ} {I : Type*} [Fintype I] (i₀ : I)
    (T : I → Finset (Fin n)) (k : I → ℕ)
    (hfull : T i₀ = univ) (hb : 0 < b) (hbr : b ≤ r)
    (m : ℝ) (hm : 1 ≤ m) (hn : (n:ℝ)/(r:ℝ)=m)
    (hsize : 400*(m*Fintype.card I) ≤ b)
    (hcost : (2*(b:ℝ))*(∑ i, (m+1)^(k i)*Real.exp (2-((T i).card:ℝ)/r)) ≤ 1/2) :
    0 < satMass (Fin r) T k ∧ -Real.log (satMass (Fin r) T k) ≤ 2*Real.log 2*(r:ℝ)/b := by
  classical
  let μ (i : I) := ((T i).card:ℝ)/(r:ℝ)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (hb.trans_le hbr)
  have full : μ i₀ = m := by simpa [μ,hfull] using hn
  have cap (i : I) : μ i ≤ m := by
    rw [← hn]
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show (T i).card ≤ n by simpa using (T i).card_le_univ)) rp.le
  have terminal (l : ℕ) (hl₁ : b ≤ l) (hl₂ : l < 2*b) (U : I → Finset (Fin n))
      (hu : ∀ i, |((U i).card:ℝ)/(l:ℝ)-μ i| ≤ 1) : (1/2:ℝ) ≤ satMass (Fin l) U k := by
    have term := terminal_union U k (hb.trans_le hl₁) m hm μ cap hu
    have scaled : (l:ℝ)*(∑ i, (m+1)^k i*Real.exp (2-μ i)) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl₂.le : (l:ℝ)≤2*(b:ℝ))
        (Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le))).trans hcost
    linarith
  obtain ⟨tree,ht,bal⟩ := balancedTree b hb r hbr
  have root (i : I) : |((T i).card:ℝ)-(tree.colours:ℝ)*μ i| ≤
      20*Real.sqrt (m*Fintype.card I)*Real.sqrt tree.colours := by
    rw [ht, show (r:ℝ)*μ i = (T i).card by dsimp [μ]; field_simp]
    simp; positivity
  have H := fixed_tests_branch i₀ μ k full hm hb hsize terminal tree bal T
    (fun i => by rw [hfull]; exact Finset.subset_univ _) root
  subst r
  exact large_block_log bal hb H

/-- Final choice of b; the floor loses at most a factor two.
Here rate is the per-colour size m^(t/h) exp(-m/h), not R. -/
theorem block_or_small {r b : ℕ} {rate κ C p : ℝ} (hr : 0 < rate) (hκ : 0 < κ)
    (hC : 0 ≤ C) (small : C*κ ≤ 1/2)
    (hfloor₁ : (b:ℝ) ≤ κ/rate) (hfloor₂ : κ/rate ≤ 2*(b:ℝ))
    (ha : 1-p ≤ C*((r:ℝ)*rate))
    (big : b ≤ r → 0 < p ∧ -Real.log p ≤ 2*Real.log 2*(r:ℝ)/b) :
    0 < p ∧ -Real.log p ≤ max (2*C) (4*Real.log 2/κ)*((r:ℝ)*rate) := by
  have Rn : 0 ≤ (r:ℝ)*rate := mul_nonneg (Nat.cast_nonneg _) hr.le
  by_cases h : b ≤ r
  · obtain ⟨pp,bd⟩ := big h
    have bp : 0 < (b:ℝ) := by linarith [div_pos hκ hr]
    have floor := (div_le_iff₀ hr).mp hfloor₂
    refine ⟨pp, bd.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right (2*C) _) Rn)))⟩
    rw [div_le_iff₀ bp]
    have logn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have z := mul_le_mul_of_nonneg_left floor (show 0 ≤ 2*Real.log 2 * (r:ℝ) by positivity)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg r)]
  · have rr : (r:ℝ) ≤ b := by exact_mod_cast (by omega : r ≤ b)
    have rs : (r:ℝ)*rate ≤ κ := (le_div_iff₀ hr).mp (rr.trans hfloor₁)
    obtain ⟨pp,bd⟩ := small_failure (mul_nonneg hC Rn) ha
      ((mul_le_mul_of_nonneg_left rs hC).trans small)
    refine ⟨pp,bd.trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) Rn

/-- Finite independent colouring result in a form suitable for plugging
in geometric menus. The conditions are deterministic test sizes and budget
costs, the numerical choice of block size, and a pointwise coverage statement.
In particular even the ordinary additive tail is derived here. -/
theorem fixed_tests_tail {n r b : ℕ} {I : Type*} [Fintype I] (i₀ : I) (T : I → Finset (Fin n))
    (k : I → ℕ) (hfull : T i₀ = univ) (hr : 0 < r) (hb : 0 < b)
    (m rate κ K : ℝ) (hm : 1 ≤ m) (hn : (n:ℝ)/(r:ℝ)=m)
    (hrate : 0 < rate) (hκ : 0 < κ) (hK : 0 ≤ K)
    (small : 2*κ*K ≤ 1/2)
    (floor1 : (b:ℝ) ≤ κ/rate) (floor2 : κ/rate ≤ 2*(b:ℝ))
    (hsize : 400*(m*Fintype.card I) ≤ b)
    (cost : (∑ i, (m+1)^(k i)*Real.exp (2-((T i).card:ℝ)/r)) ≤ K*rate)
    (G : (Fin n → Fin r) → Prop) (cover : ∀ w, Sat T k w → G w) :
    let p := uniformAvg (fun w => if G w then (1:ℝ) else 0)
    0 < p ∧ -Real.log p ≤ max (2*K) (4*Real.log 2/κ)*((r:ℝ)*rate) := by
  classical
  let p := uniformAvg (fun w => if G w then (1:ℝ) else 0)
  have prob : satMass (Fin r) T k ≤ p := by
    unfold satMass p uniformAvg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro w _
    by_cases h : Sat T k w
    · simp [h,cover w h]
    · simp [h]; split <;> norm_num
  let μ (i : I) := ((T i).card:ℝ)/(r:ℝ)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have cap (i : I) : μ i ≤ m := by
    rw [← hn]
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show (T i).card ≤ n by simpa using (T i).card_le_univ)) rp.le
  have ordinary : 1-p ≤ K*((r:ℝ)*rate) := by
    have hu := terminal_union T k hr m hm μ cap (by simp [μ])
    have hu' := mul_le_mul_of_nonneg_left cost rp.le
    dsimp [μ] at hu
    linarith only [hu,prob,hu', show (r:ℝ)*(K*rate)=K*((r:ℝ)*rate) by ring]
  apply block_or_small hrate hκ hK (by nlinarith [mul_nonneg hκ.le hK]) floor1 floor2 ordinary
  intro hbr
  have hbc : (2*(b:ℝ))*(∑ i, (m+1)^k i*Real.exp (2-μ i)) ≤ 1/2 := by
    have hc := mul_le_mul_of_nonneg_left cost (show 0 ≤ 2*(b:ℝ) by positivity)
    have bf := mul_le_mul_of_nonneg_right ((le_div_iff₀ hrate).mp floor1) hK
    dsimp [μ]; nlinarith only [hc,bf,small]
  obtain ⟨pos,logbd⟩ := fixed_tests_log i₀ T k hfull hb hbr m hm hn hsize hbc
  exact ⟨pos.trans_le prob, (neg_le_neg (Real.log_le_log pos prob)).trans logbd⟩

/-- Exact agreement between the iid-word average used here and the
article's geometric failure-count convention. -/
theorem actual_success {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    {n r : ℕ} (t : ℕ) (P : Fin n → ↥E) (hr : 0 < r) :
    uniformAvg (fun w : Fin n → Fin r => if ¬Vale.WindowFail E t P w then (1:ℝ) else 0) =
    1-((Vale.windowBad E r t n P).card:ℝ)/(r:ℝ)^n := by
  classical
  let B := Vale.windowBad E r t n P
  have eq : univ.filter (fun w => ¬Vale.WindowFail E t P w) = Bᶜ := by
    ext w; simp [B, Vale.windowBad_spec]
  unfold uniformAvg
  simp only [Finset.sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, eq]
  have cnt : (Bᶜ.card:ℝ)+B.card = (r:ℝ)^n := by
    exact_mod_cast (by simpa using B.card_compl_add_card : Bᶜ.card + B.card = r^n)
  change (Bᶜ.card:ℝ)/(r:ℝ)^n = 1 - (B.card:ℝ)/(r:ℝ)^n
  have hpos : (0:ℝ)<(r:ℝ)^n := pow_pos (Nat.cast_pos.mpr hr) _
  field_simp
  linarith

/-- Uniform pointwise estimates transfer to the exact worst success,
because a maximising failure word-count is attained. No compactness of E. -/
theorem worst_transfer {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    {n r : ℕ} (t : ℕ) (hne : E.Nonempty) (hr : 0 < r) (M : ℝ)
    (allP : ∀ P : Fin n → ↥E,
      let p := uniformAvg (fun w : Fin n → Fin r => if ¬Vale.WindowFail E t P w then (1:ℝ) else 0)
      0 < p ∧ -Real.log p ≤ M) :
    0 < Vale.windowWorst E r t n ∧ -Real.log (Vale.windowWorst E r t n) ≤ M := by
  classical
  obtain ⟨P,h⟩ := (Vale.windowWorst_spec E hne r t n hr).1
  have H := allP P
  dsimp only at H
  rw [actual_success E t P hr, ← h, sub_sub_cancel] at H
  exact H

end Vale.WindowLog


