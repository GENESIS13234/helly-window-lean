import Vale.WindowUpper
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Companion Lemma 5 (Short witness), with exactly one affine cap per
represented colour. Uses a finite algebraic separation argument, not a
new separation axiom or a union of several caps per colour.

The caps are open after sign reversal; on a finite list any open
affine trace is also a closed affine trace via a small intercept shift.
-/
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Product-diagonal separator for finite clouds: one strict affine
halfspace per cloud, together covering the whole vector space while
missing each respective cloud. -/
theorem product_diagonal_separator {I V : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (A : I → Finset V) (hne : ∀ i, (A i).Nonempty)
    (hfail : ¬ ∃ x : V, ∀ i, x ∈ convexHull ℝ (A i : Set V)) :
    ∃ (g : I → Module.Dual ℝ V) (b : I → ℝ),
      (∀ i, ∀ x ∈ A i, g i x ≤ b i) ∧
      (∀ x : V, ∃ i, b i < g i x) := by
  classical
  let i₀ : I := Classical.choice ‹Nonempty I›
  let T : (I → V) →ₗ[ℝ] (I → V) :=
    { toFun := fun w i => w i - w i₀
      map_add' := by
        intro x y
        ext i
        exact add_sub_add_comm _ _ _ _
      map_smul' := by
        intro c w
        ext i
        exact (smul_sub c _ _).symm }
  let F : Finset (I → V) := Fintype.piFinset A
  let B := F.image T
  have hF : (F : Set (I → V)) = Set.univ.pi (fun i => (A i : Set V)) := by
    ext w
    simp [F, Fintype.mem_piFinset, Set.mem_pi]
  have hB : (B : Set (I → V)) = T '' (F : Set (I → V)) := by simp [B]
  have hnot : (0 : I → V) ∉ convexHull ℝ (B : Set (I → V)) := by
    rw [hB, ← T.image_convexHull]
    rintro ⟨w, hw, hTw⟩
    rw [hF, convexHull_pi] at hw
    apply hfail
    refine ⟨w i₀, ?_⟩
    intro i
    have he : w i - w i₀ = 0 := congrFun hTw i
    have hi : w i = w i₀ := sub_eq_zero.mp he
    rw [← hi]
    exact hw i (Set.mem_univ _)
  obtain ⟨S,hS⟩ := Vale.WindowUpper.finiteHullHalfspaces B
  have hsep : ∃ q ∈ S, q.2 < 0 := by
    by_contra! h
    exact hnot ((hS 0).mpr (fun q hq => by simpa using h q hq))
  obtain ⟨q,hq,hqneg⟩ := hsep
  let f : Module.Dual ℝ (I → V) := q.1.comp T
  let g (i : I) : Module.Dual ℝ V := f.comp (LinearMap.single ℝ (fun _ : I => V) i)
  have decomp (w : I → V) : (∑ i, g i (w i)) = f w := by
    change (∑ i, f (Pi.single i (w i))) = f w
    rw [← map_sum, LinearMap.sum_single_apply]
  have vanish (x : V) : (∑ i, g i x) = 0 := by
    rw [← show f (fun _ : I => x) = 0 by
      change q.1 (T (fun _ : I => x)) = 0
      rw [show T (fun _ : I => x) = 0 by ext i; exact sub_self _, map_zero]]
    exact decomp (fun _ : I => x)
  have maxAt (i : I) : ∃ x ∈ A i, ∀ y ∈ A i, g i y ≤ g i x :=
    exists_max_image (A i) (g i) (hne i)
  choose z hz hmax using maxAt
  let b (i : I) := g i (z i)
  have hzF : z ∈ F := Fintype.mem_piFinset.mpr hz
  have hzB : T z ∈ B := mem_image_of_mem T hzF
  have hsumb : (∑ i, b i) < 0 := by
    change (∑ i, g i (z i)) < 0
    rw [decomp]
    exact ((hS (T z)).mp (subset_convexHull ℝ _ hzB) q hq).trans_lt hqneg
  refine ⟨g,b,hmax,?_⟩
  intro x
  by_contra! h
  have hle := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => h i)
  rw [vanish] at hle
  exact hsumb.not_ge hle

/-- Closed affine traces include every strict affine trace on a finite
label list. The conclusion is exactly a finite-list equality, not a
topological equality between open and closed halfspaces. -/
theorem open_cap_closed_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (P : Fin n → V) (g : Module.Dual ℝ V) (b : ℝ) :
    ∃ c : ℝ, ∀ j, b < g (P j) ↔ c ≤ g (P j) := by
  classical
  let S := univ.filter (fun j => b < g (P j))
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun j => g (P j)) hS
    refine ⟨g (P j), ?_⟩
    intro k
    constructor
    · intro hk
      exact hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    · intro hk
      exact ((mem_filter.mp hj).2).trans_le hk
  · have hnone : ∀ j, g (P j) ≤ b := by
      intro j
      apply le_of_not_gt
      intro h
      exact hS ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    refine ⟨b+1,?_⟩
    intro j
    constructor <;> intro h <;> linarith [hnone j]

/-- The companion short witness lemma. A failed colouring has at most
d+1 distinct represented colours and one affine halfspace per colour;
all points are covered, and the total number of charged labels is ≤t. -/
theorem euclidean_short_witness {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {n r t : ℕ}
    (P : Fin n → ↥(Set.univ : Set V)) (w : Fin n → Fin r)
    (bad : WindowFail Set.univ t P w) :
    ∃ (S : Finset (Fin r)) (g : Fin r → Module.Dual ℝ V) (b : Fin r → ℝ),
      S.card ≤ Module.finrank ℝ V+1 ∧
      (∀ x : V, ∃ a ∈ S, b a < g a x) ∧
      (∑ a ∈ S, (univ.filter (fun j => w j = a ∧ b a < g a (P j).val)).card) ≤ t := by
  classical
  obtain ⟨D,hd,hD⟩ := bad
  let A (a : Fin r) := (univ.filter (fun j => j ∉ D ∧ w j = a)).image (fun j => (P j).val)
  have he (a : Fin r) : (A a : Set V) = {y | ∃ j, j ∉ D ∧ w j = a ∧ (P j).val = y} := by
    ext y
    simp [A]
    aesop
  have hfail : ¬ ∃ x : V, ∀ a, x ∈ convexHull ℝ (A a : Set V) := by
    rintro ⟨x,hx⟩
    exact hD ⟨x,Set.mem_univ _,fun a => he a ▸ hx a⟩
  have empty_case : (∃ a, A a = ∅) →
      ∃ (S : Finset (Fin r)) (g : Fin r → Module.Dual ℝ V) (b : Fin r → ℝ),
        S.card ≤ Module.finrank ℝ V+1 ∧
        (∀ x : V, ∃ a ∈ S, b a < g a x) ∧
        (∑ a ∈ S, (univ.filter (fun j => w j = a ∧ b a < g a (P j).val)).card) ≤ t := by
    rintro ⟨a,ha⟩
    refine ⟨{a},fun _ => 0,fun _ => -1,by simp,?_ ,?_⟩
    · intro x
      exact ⟨a,mem_singleton_self _,by simp⟩
    · simp only [sum_singleton,LinearMap.zero_apply]
      apply (card_le_card ?_).trans hd
      intro j hj
      have hw := (mem_filter.mp hj).2.1
      by_contra hnot
      have hmem : (P j).val ∈ A a := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hnot,hw⟩)
      rw [ha] at hmem
      exact notMem_empty _ hmem
  by_cases hex : ∃ a, A a = ∅
  · exact empty_case hex
  have hne (a : Fin r) : (A a).Nonempty := nonempty_iff_ne_empty.mpr (fun h => hex ⟨a,h⟩)
  have hfew : ∃ S : Finset (Fin r), S.card ≤ Module.finrank ℝ V+1 ∧
      ¬ ∃ x : V, ∀ a ∈ S, x ∈ convexHull ℝ (A a : Set V) := by
    by_contra! h
    have hh := Convex.helly_theorem' (𝕜:=ℝ) (s:=(univ : Finset (Fin r)))
        (F:=fun a => convexHull ℝ (A a : Set V))
        (fun _ _ => convex_convexHull _ _)
        (fun I _ hI => by
          obtain ⟨x,hx⟩ := h I hI
          exact ⟨x, by simpa [Set.mem_iInter] using hx⟩)
    obtain ⟨x,hx⟩ := hh
    exact hfail ⟨x,by simpa [Set.mem_iInter] using hx⟩
  obtain ⟨S,hS,hSfail⟩ := hfew
  have hSnon : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hSfail ⟨0,by simp [h]⟩
  let : Nonempty ↥S := ⟨⟨hSnon.choose,hSnon.choose_spec⟩⟩
  obtain ⟨g₀,b₀,hsep,hcover⟩ := product_diagonal_separator
      (fun a : ↥S => A a.val) (fun a => hne a.val)
      (by
        rintro ⟨x,hx⟩
        apply hSfail
        exact ⟨x,fun a ha => hx ⟨a,ha⟩⟩)
  let g (a : Fin r) : Module.Dual ℝ V := if ha : a ∈ S then g₀ ⟨a,ha⟩ else 0
  let b (a : Fin r) : ℝ := if ha : a ∈ S then b₀ ⟨a,ha⟩ else 0
  refine ⟨S,g,b,hS,?_ ,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := hcover x
    exact ⟨a.val,a.property,by simpa [g,b,a.property] using ha⟩
  let T (a : Fin r) := univ.filter (fun j => w j = a ∧ b a < g a (P j).val)
  have hdis : (S : Set (Fin r)).PairwiseDisjoint T := by
    intro a _ c _ hac
    apply disjoint_left.mpr
    intro j hj hk
    exact hac ((mem_filter.mp hj).2.1.symm.trans (mem_filter.mp hk).2.1)
  have hsub : S.biUnion T ⊆ D := by
    intro j hj
    obtain ⟨a,ha,hja⟩ := mem_biUnion.mp hj
    obtain ⟨hw,hcap⟩ := (mem_filter.mp hja).2
    by_contra hnot
    have hjA : (P j).val ∈ A a := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hnot,hw⟩)
    have hmiss := hsep ⟨a,ha⟩ (P j).val hjA
    exact (not_lt_of_ge (by simpa [g,b,ha] using hmiss)) hcap
  change (∑ a ∈ S, (T a).card) ≤ t
  rw [← card_biUnion hdis]
  exact (card_le_card hsub).trans hd

/-- The manuscript's literal closed-halfspace finite-label statement. -/
theorem euclidean_short_witness_closed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {n r t : ℕ}
    (P : Fin n → ↥(Set.univ : Set V)) (w : Fin n → Fin r)
    (bad : WindowFail Set.univ t P w) :
    ∃ (S : Finset (Fin r)) (g : Fin r → Module.Dual ℝ V) (b : Fin r → ℝ),
      S.card ≤ Module.finrank ℝ V+1 ∧
      (∀ j, ∃ a ∈ S, b a ≤ g a (P j).val) ∧
      (∑ a ∈ S, (univ.filter (fun j => w j = a ∧ b a ≤ g a (P j).val)).card) ≤ t := by
  classical
  obtain ⟨S,g,b,hS,hcover,hbudget⟩ := euclidean_short_witness P w bad
  have shift (a : Fin r) := open_cap_closed_trace (fun j => (P j).val) (g a) (b a)
  let b' (a : Fin r) := (shift a).choose
  have heq (a : Fin r) (j : Fin n) :
      b a < g a (P j).val ↔ b' a ≤ g a (P j).val := (shift a).choose_spec j
  refine ⟨S,g,b',hS,?_ ,?_⟩
  · intro j
    obtain ⟨a,ha,h⟩ := hcover (P j).val
    exact ⟨a,ha,(heq a j).mp h⟩
  have hfilter (a : Fin r) :
      univ.filter (fun j => w j = a ∧ b' a ≤ g a (P j).val) =
      univ.filter (fun j => w j = a ∧ b a < g a (P j).val) := by
    ext j
    simp [heq a j]
  simpa only [hfilter] using hbudget

/-- If every represented colour is within ε of its mean count on every
halfspace, and the margin t < n/r − (d+1)ε holds, no failure is possible.
This completes the deterministic implication used in the companion
small-deviation lower probability bound. -/
theorem affine_balance_success {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {n r t : ℕ}
    (P : Fin n → ↥(Set.univ : Set V)) (w : Fin n → Fin r) (ε : ℝ)
    (hr : 0 < r) (hε : 0 ≤ ε)
    (margin : (t:ℝ) < (n:ℝ)/r - ((Module.finrank ℝ V:ℝ)+1)*ε)
    (hbal : ∀ a (g : Module.Dual ℝ V) (b : ℝ),
      ((univ.filter (fun j => b < g (P j).val)).card : ℝ)/r - ε ≤
        ((univ.filter (fun j => w j = a ∧ b < g (P j).val)).card : ℝ)) :
    ¬ WindowFail Set.univ t P w := by
  classical
  intro bad
  obtain ⟨S,g,b,hS,cover,hbudget⟩ := euclidean_short_witness P w bad
  let H (a : Fin r) := univ.filter (fun j => b a < g a (P j).val)
  have hcover : univ ⊆ S.biUnion H := by
    intro j _
    obtain ⟨a,ha,h⟩ := cover (P j).val
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hsum : n ≤ ∑ a ∈ S, (H a).card := by
    simpa using (card_le_card hcover).trans card_biUnion_le
  have hbal' := sum_le_sum (fun a (_ : a ∈ S) => hbal a (g a) (b a))
  have hsreal : (n:ℝ) ≤ ∑ a ∈ S, ((H a).card : ℝ) := by exact_mod_cast hsum
  have hsdiv := div_le_div_of_nonneg_right hsreal (show (0:ℝ) ≤ r by positivity)
  have hb : (∑ a ∈ S, ((univ.filter (fun j => w j = a ∧ b a < g a (P j).val)).card : ℝ)) ≤ t := by
    exact_mod_cast hbudget
  have hcard : (S.card:ℝ) ≤ (Module.finrank ℝ V:ℝ)+1 := by exact_mod_cast hS
  have hce := mul_le_mul_of_nonneg_right hcard hε
  change (∑ a ∈ S, (((H a).card:ℝ)/r-ε)) ≤ _ at hbal'
  rw [sum_sub_distrib] at hbal'
  simp_rw [div_eq_mul_inv, ← sum_mul] at hbal'
  simp only [sum_const, nsmul_eq_mul] at hbal'
  simp only [div_eq_mul_inv] at hsdiv margin
  linarith

/-- The exact deterministic margin for the small-deviation lower
probability proof: uniform closed-halfspace discrepancy at most
s/(2(d+1)) is sufficient to guarantee tolerance. -/
theorem balanced_implies_tolerance {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {n r t : ℕ}
    (P : Fin n → ↥(Set.univ : Set V)) (w : Fin n → Fin r)
    (hr : 0 < r) (hs : 0 < (n:ℝ)/r-(t:ℝ))
    (hbal : ∀ a (g : Module.Dual ℝ V) (b : ℝ),
      |((univ.filter (fun j => w j = a ∧ b ≤ g (P j).val)).card : ℝ) -
        ((univ.filter (fun j => b ≤ g (P j).val)).card : ℝ)/r| ≤
      ((n:ℝ)/r-(t:ℝ))/(2*((Module.finrank ℝ V:ℝ)+1))) :
    ¬ WindowFail Set.univ t P w := by
  classical
  let a : ℝ := (Module.finrank ℝ V:ℝ)+1
  let s := (n:ℝ)/r-(t:ℝ)
  let ε := s/(2*a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hm : a*ε = s/2 := by
    dsimp [ε]
    field_simp [ha.ne'] <;> ring
  apply affine_balance_success P w ε hr hε
  · change (t:ℝ) < (n:ℝ)/r-a*ε
    rw [hm]
    dsimp [s]
    linarith
  · intro c g b
    obtain ⟨b',heq⟩ := open_cap_closed_trace (fun j => (P j).val) g b
    have h₁ : univ.filter (fun j => b < g (P j).val) =
        univ.filter (fun j => b' ≤ g (P j).val) := by ext j; simp [heq j]
    have h₂ : univ.filter (fun j => w j = c ∧ b < g (P j).val) =
        univ.filter (fun j => w j = c ∧ b' ≤ g (P j).val) := by ext j; simp [heq j]
    rw [h₁,h₂]
    have h := (abs_le.mp (hbal c g b')).1
    change -ε ≤ _ at h
    linarith

end
end Vale.CompanionSmall
