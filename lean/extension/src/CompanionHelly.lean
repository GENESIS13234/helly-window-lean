import Vale.WindowResults
import CompanionInfinite
import CompanionTargets
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact zero-tolerance part and infinite-Helly-number branch of the
companion manuscript's Helly-coefficient theorem.

The finite limit is a consequence of the previously fully verified
stronger fixed-tolerance quantile theorem. The infinite branch has no
dimension-dependent argument and uses a minimal infeasible family
of arbitrarily large cardinality.
-/
namespace Vale.Companion
open Finset Filter
open scoped Topology

theorem uniformLeadingHellyCoefficient : UniformLeadingHellyCoefficientTarget := by
  intro h hh ρ ε ρpos ρlt εpos
  obtain ⟨K, hK, r₀, hr₀, estimate⟩ := windowTheorem1.1 h 0 ρ hh ρpos ρlt
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨r₁, cut⟩ := eventually_atTop.1 (hlog.eventually_gt_atTop (K / ε))
  refine ⟨max r₀ r₁, hr₀.trans (le_max_left _ _), ?_⟩
  intro V _ _ _ E ne helly r hr
  have hr₂ : 2 ≤ r := hr₀.trans ((le_max_left _ _).trans hr)
  have rpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have logpos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have dpos := mul_pos rpos logpos
  obtain ⟨q, qtarget, qb⟩ := estimate V E ne helly r ((le_max_left _ _).trans hr)
  refine ⟨q, qtarget, ?_⟩
  have eq : (q : ℝ) / ((r : ℝ) * Real.log (r : ℝ)) - (h : ℝ) =
      ((q : ℝ) - windowCenter h 0 r) / ((r : ℝ) * Real.log (r : ℝ)) := by
    unfold windowCenter
    simp only [Nat.cast_zero, zero_mul, add_zero]
    field_simp [dpos.ne']
  rw [eq, abs_div, abs_of_pos dpos, div_lt_iff₀ dpos]
  have cv : K < ε * Real.log (r : ℝ) := by
    have H := cut r ((le_max_right _ _).trans hr)
    have H' := (div_lt_iff₀ εpos).mp H
    linarith
  calc
    |(q : ℝ) - windowCenter h 0 r| ≤ K * r := qb
    _ < (ε * Real.log (r : ℝ)) * r := mul_lt_mul_of_pos_right cv rpos
    _ = ε * ((r : ℝ) * Real.log (r : ℝ)) := by ring

/-- Every colour count r≥2 admits the least positive zero-tolerance
quantile. This avoids interpreting an undefined finite-r threshold. -/
theorem finiteHelly_zeroTolerance_quantile {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (E : Set V) (ne : E.Nonempty)
    (h : ℕ) (hh : 0 < h) (helly : RestrictedHelly E h)
    (r : ℕ) (hr : 2 ≤ r) (ρ : ℝ) (hρ : ρ < 1) :
    ∃ q : ℕ, WindowQuantile E r 0 ρ q := by
  classical
  obtain ⟨M,K,hM,hK,tail⟩ := windowUpper h 0 hh
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have pρ : 0 < 1-ρ := by linarith
  let X : ℝ := K*(r:ℝ)/(1-ρ)
  have xp : 0 < X := div_pos (mul_pos hK rp) pρ
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max ((r:ℝ)*M) ((r:ℝ)*h*Real.log X)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n from zero_lt_one.trans hn1)
  have hm : M ≤ (n:ℝ)/r := by
    apply (le_div_iff₀ rp).mpr
    have H := ((le_max_left ((r:ℝ)*M) ((r:ℝ)*h*Real.log X)).trans
      (le_max_right 1 _)).trans hn.le
    linarith only [H]
  have hx : Real.log X < ((n:ℝ)/r)/h := by
    rw [div_div,lt_div_iff₀ (mul_pos rp hp)]
    have H := ((le_max_right ((r:ℝ)*M) ((r:ℝ)*h*Real.log X)).trans
      (le_max_right 1 _)).trans_lt hn
    linarith only [H]
  have expb := Real.exp_lt_exp.mpr (neg_lt_neg hx)
  rw [Real.exp_neg (Real.log X),Real.exp_log xp] at expb
  have rateb : K*windowRate h 0 r n < 1-ρ := by
    have expb' : Real.exp (-((n:ℝ)/r)/h) < X⁻¹ := by
      simpa only [neg_div] using expb
    have rzero : Real.rpow ((n:ℝ)/r) 0 = 1 := Real.rpow_zero _
    unfold windowRate
    rw [Nat.cast_zero,zero_div,rzero,mul_one]
    calc
      _ = K*(r:ℝ)*Real.exp (-((n:ℝ)/r)/h) := by ring
      _ < K*(r:ℝ)*X⁻¹ := mul_lt_mul_of_pos_left expb' (mul_pos hK rp)
      _ = 1-ρ := by dsimp [X]; field_simp
  have H := tail V E ne helly r n hr hm
  have ex : ∃ k : ℕ, 0 < k ∧ ρ ≤ windowWorst E r 0 k := ⟨n,hn0,by linarith⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ hk => Nat.find_min' ex hk⟩

/-- The manuscript's exact pointwise limit statement. Nonempty E prevents
the least finite bound from being zero (already witnessed by {∅}). -/
theorem leadingHellyCoefficient : LeadingHellyCoefficientTarget := by
  classical
  intro V _ _ _ E ne h helly ρ ε hp hp' he
  have hh : 0 < h := by
    have cv : ∀ F ∈ ({∅} : Finset (Set V)), Convex ℝ F := by
      intro F hF
      rw [mem_singleton.mp hF]
      exact convex_empty
    have miss : ¬ ∃ x ∈ E, ∀ F ∈ ({∅} : Finset (Set V)), x ∈ F := by
      rintro ⟨x, _, hx⟩
      exact hx ∅ (mem_singleton_self _)
    obtain ⟨T, _, le, bad⟩ := helly.1 _ cv miss
    have tpos : T.Nonempty := by
      by_contra no
      obtain ⟨x,hx⟩ := ne
      exact bad ⟨x,hx,fun F hf => (no ⟨F,hf⟩).elim⟩
    exact lt_of_lt_of_le (card_pos.mpr tpos) le
  obtain ⟨r₀,h₀,cut⟩ := uniformLeadingHellyCoefficient h hh ρ ε hp hp' he
  exact ⟨r₀,h₀,cut V E ne helly⟩

/-- Canonical numerical representative of the least positive quantile.
The value zero is only an out-of-domain sentinel; the next theorem proves
eventual genuine attainment before taking the ratio. -/
noncomputable def canonicalQuantile {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t : ℕ) (ρ : ℝ) : ℕ := by
  classical
  exact if ex : ∃ q : ℕ, WindowQuantile E r t ρ q then ex.choose else 0

theorem canonicalQuantile_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t : ℕ) (ρ : ℝ) (q : ℕ)
    (h : WindowQuantile E r t ρ q) :
    canonicalQuantile E r t ρ = q := by
  classical
  unfold canonicalQuantile
  let ex : ∃ q : ℕ, WindowQuantile E r t ρ q := ⟨q,h⟩
  rw [dite_eq_left ex]
  exact ex.choose_spec.unique h

theorem leadingHellyCoefficient_limit {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (E : Set V) (ne : E.Nonempty)
    (h : ℕ) (helly : RestrictedHelly E h) (ρ : ℝ) (hp : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (fun r : ℕ =>
      (canonicalQuantile E r 0 ρ : ℝ)/((r : ℝ)*Real.log (r : ℝ))) atTop (𝓝 (h : ℝ)) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨r₀,_,cut⟩ := leadingHellyCoefficient V E ne h helly ρ ε hp h1 he
  apply eventually_atTop.2
  refine ⟨r₀,?_⟩
  intro r hr
  obtain ⟨q,hq,err⟩ := cut r hr
  rw [Real.dist_eq,canonicalQuantile_eq E r 0 ρ q hq]
  exact err

/-- Exact finite- and infinite-Helly leading-coefficient branches, both
unconditional. This is not the full HellyCoefficientTarget, which additionally
requires the growing-tolerance large-deviation theorem. -/
theorem hellyLeadingAndInfinite : LeadingHellyCoefficientTarget ∧ InfiniteHellyTarget :=
  ⟨leadingHellyCoefficient,infiniteHelly⟩

end Vale.Companion
