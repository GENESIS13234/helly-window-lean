import Vale.WindowTargets
open Finset
namespace DAcceptance

/-- An independent theorem about the project's actual bad event: a coupon count,
not an approximation and not a new definition of the event. -/
theorem singletonWindowFail {n r t : ℕ} (z : ℝ) (w : Fin n → Fin r) :
    Vale.WindowFail ({z} : Set ℝ) t (fun _ => ⟨z, rfl⟩) w ↔
      ∃ a, (univ.filter (fun j => w j = a)).card ≤ t := by
  classical
  constructor
  · rintro ⟨D, hD, bad⟩
    by_contra absent
    apply bad
    refine ⟨z, rfl, ?_⟩
    intro a
    have ns : ¬ (univ.filter (fun j => w j = a)) ⊆ D :=
      fun sub => absent ⟨a, (card_le_card sub).trans hD⟩
    obtain ⟨j,hj,out⟩ := Finset.not_subset.mp ns
    exact subset_convexHull ℝ _ ⟨j,out,(mem_filter.mp hj).2,rfl⟩
  · rintro ⟨a,small⟩
    let D := univ.filter (fun j => w j = a)
    refine ⟨D,small,?_⟩
    rintro ⟨x,_,ok⟩
    have empty : {y : ℝ | ∃ j : Fin n, j ∉ D ∧ w j = a ∧ z = y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (by
        rintro y ⟨j,out,hj,_⟩
        exact out (mem_filter.mpr ⟨mem_univ _,hj⟩))
    have hh := ok a
    change x ∈ convexHull ℝ {y : ℝ | ∃ j : Fin n, j ∉ D ∧ w j = a ∧ z = y} at hh
    rw [empty,convexHull_empty] at hh
    exact hh

theorem singletonHelly (z : ℝ) : Vale.RestrictedHelly ({z} : Set ℝ) 1 := by
  classical
  constructor
  · intro S convex bad
    have badmember : ∃ F ∈ S, z ∉ F := by
      by_contra! good
      exact bad ⟨z,rfl,good⟩
    obtain ⟨F,hF,hx⟩ := badmember
    refine ⟨{F},singleton_subset_iff.mpr hF,by simp,?_⟩
    rintro ⟨x,rfl,mem⟩
    exact hx (mem F (mem_singleton_self _))
  · intro k hk
    by_contra zero
    have eq : k = 0 := by omega
    subst k
    obtain ⟨T,_,size,bad⟩ := hk ({∅} : Finset (Set ℝ)) (by simp [convex_empty])
      (by rintro ⟨x,_,all⟩; exact all ∅ (mem_singleton_self _))
    have et : T=∅ := card_eq_zero.mp (by omega)
    subst T
    exact bad ⟨z,rfl,by simp⟩
#print axioms DAcceptance.singletonWindowFail
#print axioms DAcceptance.singletonHelly

/-- Executable event on ALL words, deliberately specified independently. -/
def failWords (n r t : ℕ) : Finset (Fin n → Fin r) :=
  univ.filter (fun w => ∃ a : Fin r, (univ.filter (fun j => w j = a)).card ≤ t)

theorem singletonWorst (n r t : ℕ) (hr : 0 < r) (z : ℝ) :
    Vale.windowWorst ({z} : Set ℝ) r t n =
      1 - ((failWords n r t).card : ℝ) / (r : ℝ)^n := by
  classical
  have same (P : Fin n → ↥({z} : Set ℝ)) :
      Vale.windowBad ({z} : Set ℝ) r t n P = failWords n r t := by
    have eq : P = fun _ => (⟨z, rfl⟩ : ↥({z} : Set ℝ)) := by
      funext i; exact Subtype.ext ((P i).property)
    rw [eq]
    ext w
    rw [Vale.windowBad_spec, singletonWindowFail]
    simp [failWords]
  obtain ⟨⟨P,eq⟩,_⟩ := Vale.windowWorst_spec ({z} : Set ℝ)
    (Set.singleton_nonempty z) r t n hr
  rw [same P] at eq
  linarith

theorem actualQuantile : Vale.WindowQuantile ({0} : Set ℝ) 2 1 (5/8) 5 := by
  have a1 : (failWords 1 2 1).card = 2 := by decide
  have a2 : (failWords 2 2 1).card = 4 := by decide
  have a3 : (failWords 3 2 1).card = 8 := by decide
  have a4 : (failWords 4 2 1).card = 10 := by decide
  have a5 : (failWords 5 2 1).card = 12 := by decide
  constructor
  · refine ⟨by decide,?_⟩
    rw [singletonWorst 5 2 1 (by decide) 0,a5]
    norm_num
  · rintro n ⟨hn,hp⟩
    by_contra hc
    rw [singletonWorst n 2 1 (by decide) 0] at hp
    have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases cases with s|s|s|s <;> subst n <;> norm_num [a1,a2,a3,a4] at hp

#print axioms DAcceptance.singletonWorst
#print axioms DAcceptance.actualQuantile
end DAcceptance
