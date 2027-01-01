import CompanionPilotUniform
import CompanionHellyGrowth
import CompanionFailureAlgebra
namespace Vale.CompanionUpper
open Finset Vale.WindowUpper Vale.CompanionLarge Vale.CompanionPacking
open scoped BigOperators

noncomputable def hellyFailureConst (h : ℕ) : ℝ :=
    (oneColourConst (hellyGrowthC h) (hellyGrowthV h))^h*Real.exp (32+(h:ℝ))
def hellyFailurePower (h : ℕ) : ℕ := (1+16*hellyGrowthV h)*h

theorem oneColourConst_one (C : ℝ) (v : ℕ) : 1≤oneColourConst C v := by
  unfold oneColourConst
  linarith [mul_nonneg (le_trans zero_le_one (fullSupK_one C v)) (Real.exp_pos (pilotUniformError C v)).le]

theorem hellyFailureConst_one (h : ℕ) : 1≤hellyFailureConst h := by
  unfold hellyFailureConst
  have H := one_le_pow₀ (oneColourConst_one (hellyGrowthC h) (hellyGrowthV h)) (n:=h)
  have E : 1≤Real.exp (32+(h:ℝ)) := Real.one_le_exp (by positivity)
  exact one_le_mul_of_one_le_of_one_le H E

/-- Actual uniform polynomial-rate failure bound, the high-success
half of the growing-tolerance upper-probability proof. -/
theorem finiteHelly_failure_polynomial_fixed {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {h n r t : ℕ} (E : Set V) (ne : E.Nonempty)
    (hh : 0<h) (helly : Vale.RestrictedHelly E h) (P : Fin n→↥E)
    (hn : 0<n) (hr : 2≤r) (ht : (t:ℝ)≤Vale.Companion.mean n r)
    (hJ : 2≤Vale.Companion.rate n r t) :
    mass (Vale.windowBad E r t n P) ≤
      hellyFailureConst h*(Vale.Companion.Q n r t)^(hellyFailurePower h)*
        (Vale.Companion.R h n r t)^h := by
  classical
  let J := Vale.Companion.rate n r t
  let Q := Vale.Companion.Q n r t
  let m := Vale.Companion.mean n r
  let lam := if t=0 then Real.log Q else min (Real.log (((n:ℝ)-t)/(((r:ℝ)-1)*t))) (Real.log Q)
  let C := hellyGrowthC h
  let v := hellyGrowthV h
  let K := oneColourConst C v*Q^(16*v)
  have Q1 : 1≤Q := by dsimp [Q,Vale.Companion.Q]; linarith
  have Qp : 0<Q := by linarith
  have K1 : 1≤K := one_le_mul_of_one_le_of_one_le (oneColourConst_one C v) (one_le_pow₀ Q1)
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have r1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have r2 : (2:ℝ)≤r := by exact_mod_cast hr
  have mp : 0<m := div_pos np rp
  have clip := natural_rate_clipping hn hr ht hJ
  dsimp only at clip
  have lam0 : 0≤lam := clip.1
  have Jm : J≤2*m := by
    change Vale.Companion.rate n r t≤2*((n:ℝ)/r)
    rw [rate_bernoulliKL hn hr]
    exact rate_upper_mean np r2 (Nat.cast_nonneg t) ht
  have siz (a : ℝ) (ha : 2≤a) := natural_clipped_size_bounds hn hr ha ht hJ
  have grow : PolynomialGrowth (unionTraces P h) C v := unionTraces_hellyGrowth P ne helly
  have tail (a : Fin r) (u : ℝ) (u0 : 0≤u) (uJ : u≤J) :
      avg (fun w : Fin n→Fin r => if ∃ X∈unionTraces P h, u≤score X a w lam then (1:ℝ) else 0)
          ≤ K*Real.exp (-u) := by
    exact oneColour_uniform hr (unionTraces P h) (full_mem_unionTraces P hh) C m J lam u v
      (hellyGrowthV_pos hh) (hellyGrowthC_nonneg h) hJ Jm lam0 u0 uJ
      (by change m/2≤m; linarith) (by change m≤2*m; linarith)
      (fun a ha => (siz a ha).1) (siz r r2).2.1 (fun a ha => (siz a ha).2.2.2) grow a
  have H := finiteHelly_clippedFailureFromTail E helly P hn hr ht hJ K K1 tail
  exact H.trans (rounded_bound_to_rate (v:=16*v) hh hr hJ (oneColourConst C v)
    (le_trans zero_le_one (oneColourConst_one C v)))

/-- Uniform over all finite-dimensional ambient spaces and over all
placements, using the exact worst-case finite probability. -/
theorem finiteHelly_failure_polynomial {h : ℕ} (hh : 0<h) :
    ∃ D : ℝ,0<D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → Vale.RestrictedHelly E h →
        ∀ n r t : ℕ,0<n → 2≤r → (t:ℝ)≤Vale.Companion.mean n r →
          2≤Vale.Companion.rate n r t →
          1-Vale.windowWorst E r t n ≤
            Real.rpow (Vale.Companion.Q n r t) D*(Vale.Companion.R h n r t)^h := by
  let A := hellyFailureConst h
  let k := hellyFailurePower h
  let D : ℝ := (k:ℝ)+2*Real.log A
  have A1 : 1≤A := hellyFailureConst_one h
  have Ap : 0<A := zero_lt_one.trans_le A1
  have Al : 0≤Real.log A := Real.log_nonneg A1
  have kp : 0<k := Nat.mul_pos (by omega) hh
  have Dp : 0<D := by dsimp [D]; positivity
  refine ⟨D,Dp,?_⟩
  intro V _ _ _ E ne helly n r t hn hr ht hJ
  obtain ⟨P,Peq⟩ := (Vale.windowWorst_spec E ne r t n (by omega)).1
  have H := finiteHelly_failure_polynomial_fixed E ne hh helly P hn hr ht hJ
  rw [Peq]
  refine H.trans ?_
  let Q := Vale.Companion.Q n r t
  let R := Vale.Companion.R h n r t
  have Q4 : 4≤Q := by dsimp [Q,Vale.Companion.Q]; linarith
  have Qp : 0<Q := by linarith
  have Rn : 0≤R := by dsimp [R,Vale.Companion.R]; positivity
  change A*Q^k*R^h≤Q^D*R^h
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg Rn _)
  exact absorb_coefficient A1 Q4

end Vale.CompanionUpper
