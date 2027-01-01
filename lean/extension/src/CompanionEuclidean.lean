import CompanionHelly
import Vale.WindowAffine
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identification of the Euclidean coefficient and the t=0 leading-scale
consequences; independent of the unformalized growing-t estimates. -/
namespace Vale.Companion
open Finset Filter
open scoped Topology

/-- The actual (least) unrestricted Helly number of the ambient finite
dimensional real vector space is exactly its dimension plus one. -/
theorem unrestrictedHelly {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    RestrictedHelly (Set.univ : Set V) (Module.finrank ℝ V+1) := by
  classical
  have upper : HellyBound (Set.univ : Set V) (Module.finrank ℝ V+1) := by
    intro S conv miss
    by_contra small
    have sub (T : Finset (Set V)) (hT : T ⊆ S)
        (le : T.card ≤ Module.finrank ℝ V+1) :
        (⋂₀ (T : Set (Set V))).Nonempty := by
      by_contra bad
      apply small
      refine ⟨T,hT,le,?_⟩
      rintro ⟨x,_,hx⟩
      exact bad ⟨x, Set.mem_sInter.mpr hx⟩
    obtain ⟨x,hx⟩ := Convex.helly_theorem_set' (𝕜 := ℝ) conv sub
    exact miss ⟨x,Set.mem_univ _,Set.mem_sInter.mp hx⟩
  have ex : ∃ k : ℕ, HellyBound (Set.univ : Set V) k := ⟨_,upper⟩
  have least : RestrictedHelly (Set.univ : Set V) (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hk => Nat.find_min' ex hk⟩
  have hle : Nat.find ex ≤ Module.finrank ℝ V+1 := Nat.find_min' ex upper
  have hlo := WindowAffine.finrank_lt (Set.univ : Set V) least (by simp)
  have eq : Nat.find ex = Module.finrank ℝ V+1 := by omega
  rw [← eq]
  exact least

theorem euclideanHelly (d : ℕ) : RestrictedHelly (Set.univ : Set (Point d)) (d+1) := by
  simpa only [Point,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    (unrestrictedHelly (V := Point d))

/-- Once the generalized quantitative theorem is established, its
Euclidean analogue follows immediately (with a=d+1). No geometry needs
to be assumed separately. -/
theorem euclideanLargeDeviation_of_helly
    (h : FiniteHellyLargeDeviationTarget) : LargeDeviationTarget := by
  intro d _
  obtain ⟨C,J₀,hC,hJ,bd⟩ := h (d+1) (by omega)
  refine ⟨C,J₀,hC,hJ,?_⟩
  intro n r t hn hr ht hJ₀
  apply bd (Point d) Set.univ Set.univ_nonempty (euclideanHelly d) n r t hn hr ht hJ₀

private theorem worst_monotone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (r : ℕ) (hr : 0 < r) (t : ℕ) :
    Monotone (windowWorst E r t) ∧ ∀ n, 0 ≤ windowWorst E r t n :=
  Window.actual_probability E hr
    (fun n P => windowBad E r t n P)
    (fun n P c => windowBad_spec E r t n P c)
    (windowWorst E r t) (fun n => windowWorst_spec E ne r t n hr)

private theorem worst_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (r : ℕ) (hr : 0 < r) (t n : ℕ) :
    windowWorst E r t n ≤ 1 := by
  obtain ⟨P, hP⟩ := (windowWorst_spec E ne r t n hr).1
  have hnon : 0 ≤ ((windowBad E r t n P).card : ℝ)/(r : ℝ)^n :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  linarith only [hP,hnon]

/-- Exact t=0 leading-threshold part of Corollary 2, with both limits and
all sample-size sequences in the stated regimes. -/
theorem zeroToleranceThreshold (d : ℕ) (n : ℕ → ℕ)
    (npos : ∀ᶠ r : ℕ in atTop, 1 ≤ n r) (ε : ℝ) (ep : 0 < ε) (e1 : ε < 1) :
    ((∀ᶠ r : ℕ in atTop, (1+ε)*(d+1 : ℝ)*(r : ℝ)*Real.log (r : ℝ) ≤ (n r : ℝ)) →
      Tendsto (fun r : ℕ => euclideanWorst d r 0 (n r)) atTop (𝓝 1)) ∧
    ((∀ᶠ r : ℕ in atTop, (n r : ℝ) ≤ (1-ε)*(d+1 : ℝ)*(r : ℝ)*Real.log (r : ℝ)) →
      Tendsto (fun r : ℕ => euclideanWorst d r 0 (n r)) atTop (𝓝 0)) := by
  let E : Set (Point d) := Set.univ
  have ne : E.Nonempty := Set.univ_nonempty
  have hE : RestrictedHelly E (d+1) := euclideanHelly d
  let a : ℝ := (d+1 : ℝ)
  have ap : 0 < a := by dsimp [a]; positivity
  let tol : ℝ := ε*a/2
  have tolpos : 0 < tol := by dsimp [tol]; positivity
  have acu (ρ : ℝ) (hp : 0 < ρ) (h1 : ρ < 1) :
      ∀ᶠ r : ℕ in atTop, ∃ q : ℕ, WindowQuantile E r 0 ρ q ∧
        |(q : ℝ)/((r : ℝ)*Real.log (r : ℝ))-a| < tol := by
    obtain ⟨r₀, _, cut⟩ := leadingHellyCoefficient (Point d) E ne
      (d+1) hE ρ tol hp h1 tolpos
    apply eventually_atTop.2
    exact ⟨r₀,fun r hr => by simpa [a] using cut r hr⟩
  have rge : ∀ᶠ r : ℕ in atTop, 2 ≤ r := eventually_ge_atTop 2
  constructor
  · intro high
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let ρ : ℝ := 1-min (δ/2) (1/2)
    have hp : 0 < ρ := by
      dsimp [ρ]
      have hm := min_le_right (δ/2) (1/2 : ℝ)
      linarith
    have h1 : ρ < 1 := by
      dsimp [ρ]
      have hm : 0 < min (δ/2) (1/2 : ℝ) := lt_min (by positivity) (by norm_num)
      linarith
    have hρ : 1-ρ < δ := by
      dsimp [ρ]
      have hm := min_le_left (δ/2) (1/2 : ℝ)
      linarith
    filter_upwards [high,rge,acu ρ hp h1] with r hi hr hquantile
    obtain ⟨q,qh,qe⟩ := hquantile
    have rp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have lp : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    have dp := mul_pos rp lp
    have q1 : (q : ℝ) < (1+ε)*a*((r : ℝ)*Real.log (r : ℝ)) := by
      apply (div_lt_iff₀ dp).mp
      have H := (abs_lt.mp qe).2
      dsimp [tol] at H
      nlinarith only [H,mul_pos ep ap]
    have qn : q ≤ n r := by
      have hi' : (1+ε)*a*((r : ℝ)*Real.log (r : ℝ)) ≤ (n r : ℝ) := by
        simpa only [a,mul_assoc] using hi
      exact_mod_cast (q1.le.trans hi')
    have lower := (worst_monotone E ne r (by omega) 0).1 qn
    have pL : ρ ≤ windowWorst E r 0 (n r) := qh.1.2.trans lower
    have pH := worst_le_one E ne r (by omega) 0 (n r)
    change dist (windowWorst E r 0 (n r)) 1 < δ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr pH)]
    linarith
  · intro low
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let ρ : ℝ := min (δ/2) (1/2)
    have hp : 0 < ρ := lt_min (by positivity) (by norm_num)
    have h1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hρ : ρ < δ := by
      dsimp [ρ]
      have hm := min_le_left (δ/2) (1/2 : ℝ)
      linarith
    filter_upwards [low,rge,npos,acu ρ hp h1] with r lo hr hn hquantile
    obtain ⟨q,qh,qe⟩ := hquantile
    have rp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have lp : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    have dp := mul_pos rp lp
    have q1 : (1-ε)*a*((r : ℝ)*Real.log (r : ℝ)) < (q : ℝ) := by
      apply (lt_div_iff₀ dp).mp
      have H := (abs_lt.mp qe).1
      dsimp [tol] at H
      nlinarith only [H,mul_pos ep ap]
    have nq : n r < q := by
      have lo' : (n r : ℝ) ≤ (1-ε)*a*((r : ℝ)*Real.log (r : ℝ)) := by
        simpa only [a,mul_assoc] using lo
      exact_mod_cast (lo'.trans_lt q1)
    have pU : windowWorst E r 0 (n r) < ρ := by
      by_contra! h
      exact nq.not_ge (qh.2 (show n r ∈ {k : ℕ | 0 < k ∧ ρ ≤ windowWorst E r 0 k} from
        ⟨by omega,h⟩))
    have pN := (worst_monotone E ne r (by omega) 0).2 (n r)
    change dist (windowWorst E r 0 (n r)) 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg pN]
    exact pU.trans hρ

end Vale.Companion
