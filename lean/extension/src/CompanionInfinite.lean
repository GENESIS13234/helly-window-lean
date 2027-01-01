import CompanionTargets
import Vale.Witness
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Infinite Helly number: arbitrarily large minimal infeasible families,
and an explicit all-failing placement. No probability-tail hypothesis. -/
namespace Vale.Companion
open Finset

/-- Equivalent to the defining finite certificate property before imposing
leastness. For infinite Helly number no natural number has this property. -/
def HellyBound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (k : ℕ) : Prop :=
  ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
    (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
    ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F

theorem infiniteHelly_no_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (inf : ¬ ∃ h : ℕ, RestrictedHelly E h) :
    ¬ ∃ k : ℕ, HellyBound E k := by
  classical
  intro ex
  apply inf
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hk => Nat.find_min' ex hk⟩

/-- Arbitrarily large minimal infeasible subfamilies and their witness sites.
The proof does not assume E convex or closed. -/
theorem infiniteHelly_sites {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (inf : ¬ ∃ h : ℕ, RestrictedHelly E h) (n : ℕ) :
    ∃ (k : ℕ) (C : Fin k → Set V) (z : Fin k → V),
      n < k ∧ (∀ i, Convex ℝ (C i)) ∧ (¬ ∃ x ∈ E, ∀ i, x ∈ C i) ∧
      (∀ i, z i ∈ E) ∧ (∀ i j, i ≠ j → z i ∈ C j) ∧ Function.Injective z := by
  classical
  have nob : ¬ HellyBound E n := fun b => infiniteHelly_no_bound E inf ⟨n,b⟩
  have badS : ∃ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) ∧
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) ∧
      ∀ T ⊆ S, T.card ≤ n → ∃ x ∈ E, ∀ F ∈ T, x ∈ F := by
    by_contra no
    apply nob
    intro S cv miss
    by_contra small
    apply no
    refine ⟨S,cv,miss,?_⟩
    intro T sub le
    by_contra nx
    exact small ⟨T,sub,le,nx⟩
  obtain ⟨S,cv,miss,small⟩ := badS
  let hit (m : ℕ) : Prop := ∃ T ⊆ S, T.card = m ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F
  have ex : ∃ m, hit m := ⟨S.card, S, Subset.rfl, rfl, miss⟩
  let k := Nat.find ex
  obtain ⟨T, sub, card, bad⟩ := Nat.find_spec ex
  have kl : n < k := by
    by_contra! le
    exact bad (small T sub (card.trans_le le))
  have minimal (A : Finset (Set V)) (hA : A ⊆ T) (lt : A.card < k) :
      ∃ x ∈ E, ∀ F ∈ A, x ∈ F := by
    by_contra no
    exact (Nat.find_min' ex (show hit A.card from ⟨A,hA.trans sub,rfl,no⟩)).not_gt lt
  let e : Fin k ≃ ↥T :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥T = k by rw [Fintype.card_coe, card])).symm
  let C (i : Fin k) := (e i).val
  have fail : ¬ ∃ x ∈ E, ∀ i, x ∈ C i := by
    rintro ⟨x,hx,all⟩
    apply bad
    refine ⟨x,hx,?_⟩
    intro F hf
    obtain ⟨i,hi⟩ := e.surjective ⟨F,hf⟩
    have eq : C i = F := congrArg Subtype.val hi
    exact eq ▸ all i
  have point (i : Fin k) : ∃ x ∈ E, ∀ j, i ≠ j → x ∈ C j := by
    have lt : (T.erase (C i)).card < k := by
      rw [card_erase_of_mem (show C i ∈ T from (e i).property), card]
      omega
    obtain ⟨x,hx,good⟩ := minimal _ (erase_subset (C i) T) lt
    refine ⟨x,hx,?_⟩
    intro j ne
    apply good
    refine mem_erase.mpr ⟨?_, (e j).property⟩
    intro eq
    exact ne (e.injective (Subtype.ext eq.symm))
  let z (i : Fin k) := (point i).choose
  have hz (i : Fin k) : z i ∈ E := (point i).choose_spec.1
  have other (i j : Fin k) (ne : i ≠ j) : z i ∈ C j :=
    (point i).choose_spec.2 j ne
  refine ⟨k,C,z,kl,fun i => cv _ (sub (e i).property),fail,hz,other,?_⟩
  intro i j eq
  by_contra ne
  refine fail ⟨z i,hz i,?_⟩
  intro a
  by_cases hai : a = i
  · rw [hai, eq]
    exact other j i (Ne.symm ne)
  · exact other i a (Ne.symm hai)

/-- A configuration with at most one label per witness site cannot succeed
even at tolerance zero and at least two colours. -/
theorem infiniteHelly_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (inf : ¬ ∃ h : ℕ, RestrictedHelly E h)
    (n r t : ℕ) (hr : 2 ≤ r) : windowWorst E r t n = 0 := by
  classical
  obtain ⟨k,C,z,kl,hc,miss,hz,other,_⟩ := infiniteHelly_sites E inf n
  let site (j : Fin n) : Fin k := ⟨j.val, lt_trans j.isLt kl⟩
  have injSite : Function.Injective site := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun j : Fin k => j.val) h
  let P (j : Fin n) : ↥E := ⟨z (site j), hz (site j)⟩
  have allbad (c : Fin n → Fin r) : WindowFail E t P c := by
    refine ⟨∅, by simp, ?_⟩
    rintro ⟨x,hx,hall⟩
    have missing : ∃ i, x ∉ C i := by
      by_contra! no
      exact miss ⟨x,hx,no⟩
    obtain ⟨i,hi⟩ := missing
    have hmiss : ∃ a : Fin r, ∀ j : Fin n, c j = a → site j ≠ i := by
      by_contra no
      have missed (a : Fin r) : ∃ j, c j = a ∧ site j = i := by
        by_contra aux
        apply no
        refine ⟨a,?_⟩
        intro j hc hs
        exact aux ⟨j,hc,hs⟩
      let a : Fin r := ⟨0, by omega⟩
      let b : Fin r := ⟨1, by omega⟩
      obtain ⟨j,cj,sj⟩ := missed a
      obtain ⟨l,cl,sl⟩ := missed b
      have eq : j = l := injSite (sj.trans sl.symm)
      have ab : a = b := by
        rw [← cj, ← cl, eq]
      have z01 : (0 : ℕ) = 1 := congrArg Fin.val ab
      omega
    obtain ⟨a,ha⟩ := hmiss
    apply hi
    refine (mem_convexHull_iff.mp (hall a)) (C i) ?_ (hc i)
    rintro y ⟨j,_,hj,rfl⟩
    exact other _ _ (ha j hj)
  have bad_eq : windowBad E r t n P = univ := by
    ext c
    simp only [mem_univ, iff_true]
    exact (windowBad_spec E r t n P c).mpr (allbad c)
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have bound := windowWorst_spec E ne r t n (by omega)
  have q1 : (1:ℝ) ∈ {q : ℝ | ∃ P, q = ((windowBad E r t n P).card : ℝ)/(r : ℝ)^n} := by
    refine ⟨P,?_⟩
    simp [bad_eq, hp.ne']
  have low := bound.2 q1
  obtain ⟨P',hp'⟩ := bound.1
  have high : 1-windowWorst E r t n ≤ 1 := by
    rw [hp', div_le_one (pow_pos hp _), ← Nat.cast_pow, Nat.cast_le]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      (windowBad E r t n P').card_le_univ
  linarith

theorem infiniteHelly : InfiniteHellyTarget := by
  intro V _ _ _ E ne inf n r t _ hr
  exact infiniteHelly_zero E ne inf n r t hr

/-- Infinite Helly number entails no positive quantile; this is the
meaning of the extended-real infinite threshold in the paper. -/
theorem infiniteHelly_no_quantile {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (inf : ¬ ∃ h : ℕ, RestrictedHelly E h)
    (r t : ℕ) (hr : 2 ≤ r) (ρ : ℝ) (hp : 0 < ρ) :
    ¬ ∃ q : ℕ, WindowQuantile E r t ρ q := by
  rintro ⟨q,hq⟩
  have h := hq.1.2
  rw [infiniteHelly_zero E ne inf q r t hr] at h
  exact hp.not_ge h

end Vale.Companion
