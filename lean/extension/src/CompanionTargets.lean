import Vale.WindowTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact target statements for the companion manuscript
"The Helly number as a threshold for random Tverberg partitions",
edition 2026-12-31. These are definitions (not proven declarations).

All placement probabilities use the same finite count of ALL colour functions
as the verified window paper. For bounds involving -log p, positivity is
required explicitly: an upper finite bound in the paper with -log 0=∞ is
equivalent to positivity plus the real-log bound.
-/
namespace Vale.Companion
open Finset Filter
open scoped ENNReal Topology

abbrev Point (d : ℕ) := Fin d → ℝ
noncomputable def mean (n r : ℕ) : ℝ := (n : ℝ)/(r : ℝ)
noncomputable def rate (n r t : ℕ) : ℝ :=
  let m := mean n r
  (t : ℝ) * Real.log ((t : ℝ)/m) +
    ((n : ℝ)-t) * Real.log (((n : ℝ)-t)/((n : ℝ)-m))
noncomputable def R (a n r t : ℕ) : ℝ :=
  (r : ℝ) * Real.exp (-rate n r t / (a : ℝ))
noncomputable def Q (n r t : ℕ) : ℝ := 2+rate n r t
noncomputable def placementProbability {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t n : ℕ) (P : Fin n → ↥E) : ℝ :=
  1 - ((windowBad E r t n P).card : ℝ)/(r : ℝ)^n
noncomputable def euclideanWorst (d r t n : ℕ) : ℝ :=
  windowWorst (Set.univ : Set (Point d)) r t n

/-- The large-deviation formula, with uniform constants and no dependence
on n,r,t. This is Theorem 1 of the manuscript. -/
def LargeDeviationTarget : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ C J₀ : ℝ, 0 < C ∧ 0 < J₀ ∧
      ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t : ℝ) ≤ mean n r → J₀ ≤ rate n r t →
        let p := euclideanWorst d r t n
        let a := d+1
        let z := min (R a n r t) ((R a n r t)^a)
        0 < p ∧ Real.rpow (Q n r t) (-C) * z ≤ -Real.log p ∧
          -Real.log p ≤ Real.rpow (Q n r t) C * z

noncomputable def alpha (d : ℕ) : ℝ := ((d : ℝ)-1)/(2*d)
noncomputable def excess (n r t : ℕ) : ℝ := mean n r - (t : ℝ)
noncomputable def U (d n r t : ℕ) : ℝ := (mean n r/(excess n r t)^2)^d

def SmallRange (d n r t : ℕ) (D₀ A m₀ : ℝ) : Prop :=
  1 ≤ n ∧ 2 ≤ r ∧ m₀ ≤ mean n r ∧
    A * Real.rpow (mean n r) (alpha d) ≤ excess n r t ∧
    excess n r t ≤ D₀ * Real.sqrt (mean n r)

/-- The iid uniform placement measure: product Lebesgue measure
restricted to the unit cube of all coordinates. Each point has independent
uniform coordinates in [0,1]; the normalizing volume is 1. -/
noncomputable def cubePlacementMeasure (d n : ℕ) :
    MeasureTheory.Measure (Fin n → Point d) :=
  MeasureTheory.volume.restrict {P | ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1}

noncomputable def euclideanPlacementProbability (d n r t : ℕ)
    (P : Fin n → Point d) : ℝ :=
  placementProbability (Set.univ : Set (Point d)) r t n (fun i => ⟨P i, Set.mem_univ _⟩)

/-- The small-deviation theorem includes the random-input bound on a single
event simultaneous over all r,t in the regime, not separate exceptional
events for separate pairs. -/
def SmallDeviationTarget : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ D₀ : ℝ, 1 ≤ D₀ →
    ∃ A c C m₀ c' : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ 0 < m₀ ∧ 0 < c' ∧
      (∀ n r t : ℕ, SmallRange d n r t D₀ A m₀ →
        let p := euclideanWorst d r t n
        0 < p ∧ c*(r : ℝ)*U d n r t ≤ -Real.log p ∧
          -Real.log p ≤ C*(r : ℝ)*U d n r t) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ENNReal.ofReal (1-Real.exp (-c'*(n : ℝ))) ≤
          cubePlacementMeasure d n {P | ∀ r t : ℕ, SmallRange d n r t D₀ A m₀ →
            let p := euclideanPlacementProbability d n r t P
            0 < p ∧ c*(r : ℝ)*U d n r t ≤ -Real.log p ∧
              -Real.log p ≤ C*(r : ℝ)*U d n r t}

/-- The bounded Helly number formulation of the large-deviation formula
(Theorem 10 in the companion's numbering), constants depending only on h
and therefore uniform over the finite-dimensional ambient space and E. -/
def FiniteHellyLargeDeviationTarget : Prop :=
  ∀ h : ℕ, 0 < h →
    ∃ C J₀ : ℝ, 0 < C ∧ 0 < J₀ ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
        ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t : ℝ) ≤ mean n r → J₀ ≤ rate n r t →
          let p := windowWorst E r t n
          let z := min (R h n r t) ((R h n r t)^h)
          0 < p ∧ Real.rpow (Q n r t) (-C) * z ≤ -Real.log p ∧
            -Real.log p ≤ Real.rpow (Q n r t) C * z

/-- Uniform strengthened epsilon form (follows from the
previous fixed-tolerance window theorem). -/
def UniformLeadingHellyCoefficientTarget : Prop :=
  ∀ h : ℕ, 0 < h → ∀ ρ ε : ℝ, 0 < ρ → ρ < 1 → 0 < ε →
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
        ∀ r ≥ r₀, ∃ q : ℕ, WindowQuantile E r 0 ρ q ∧
          |(q : ℝ)/((r : ℝ)*Real.log (r : ℝ))-(h : ℝ)| < ε

/-- Original leading coefficient limit in pointwise epsilon form;
requiring an actual least positive quantile at each sufficiently large r
avoids totalizing a nonexistent quantile. -/
def LeadingHellyCoefficientTarget : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Set V), E.Nonempty → ∀ h : ℕ, RestrictedHelly E h →
    ∀ ρ ε : ℝ, 0 < ρ → ρ < 1 → 0 < ε →
      ∃ r₀ : ℕ, 2 ≤ r₀ ∧
        ∀ r ≥ r₀, ∃ q : ℕ, WindowQuantile E r 0 ρ q ∧
          |(q : ℝ)/((r : ℝ)*Real.log (r : ℝ))-(h : ℝ)| < ε

/-- Infinite Helly number means no finite least bound exists. For a nonempty
E this is equivalent to there being no finite bound at all; this equivalence
is proved separately. Unattainable positive quantiles mean the extended
threshold is infinity. -/
def InfiniteHellyTarget : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Set V), E.Nonempty → (¬ ∃ h : ℕ, RestrictedHelly E h) →
    ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → windowWorst E r t n = 0

def HellyCoefficientTarget : Prop :=
  FiniteHellyLargeDeviationTarget ∧ LeadingHellyCoefficientTarget ∧ InfiniteHellyTarget

/-- Existence corollary. Least n such that every configuration admits a
successful colouring, with k=rt+Θ_d(r t^alpha). -/
def ExistsQuantile (d r t n : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ∀ P : Fin k → ↥(Set.univ : Set (Point d)),
    ∃ c : Fin k → Fin r, ¬ WindowFail (Set.univ : Set (Point d)) t P c} n

def ExistenceCorrectionTarget : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ r : ℕ, 2 ≤ r → ∃ n : ℕ,
      ExistsQuantile d r t n ∧
      c*(r : ℝ)*Real.rpow (t : ℝ) (alpha d) ≤ (n : ℝ)-(r : ℝ)*t ∧
      (n : ℝ)-(r : ℝ)*t ≤ C*(r : ℝ)*Real.rpow (t : ℝ) (alpha d)


/-- Threshold Corollary 2 uses arbitrary sample/tolerance sequences indexed
by the colour count r. m=n/r and t≤m are eventual conditions; the finite
small-r exceptions are irrelevant to the limit. -/
def RateSequence (n t : ℕ → ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, 1 ≤ n r ∧ (t r : ℝ) ≤ mean (n r) r

def ThresholdTarget : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ B : ℝ, 0 < B ∧
      (∀ n t : ℕ → ℕ, RateSequence n t →
        ((∀ᶠ r : ℕ in atTop,
          (d+1 : ℝ)*Real.log (r : ℝ)+B*Real.log (Real.log (r : ℝ)) ≤ rate (n r) r (t r)) →
          Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 1)) ∧
        ((∀ᶠ r : ℕ in atTop,
          rate (n r) r (t r) ≤ (d+1 : ℝ)*Real.log (r : ℝ)-B*Real.log (Real.log (r : ℝ))) →
          Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 0))) ∧
      (∀ n : ℕ → ℕ, (∀ᶠ r : ℕ in atTop, 1 ≤ n r) →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ((∀ᶠ r : ℕ in atTop, (1+ε)*(d+1 : ℝ)*(r : ℝ)*Real.log (r : ℝ) ≤ (n r : ℝ)) →
            Tendsto (fun r : ℕ => euclideanWorst d r 0 (n r)) atTop (𝓝 1)) ∧
          ((∀ᶠ r : ℕ in atTop, (n r : ℝ) ≤ (1-ε)*(d+1 : ℝ)*(r : ℝ)*Real.log (r : ℝ)) →
            Tendsto (fun r : ℕ => euclideanWorst d r 0 (n r)) atTop (𝓝 0))) ∧
      (∀ n t : ℕ → ℕ, RateSequence n t →
        Tendsto (fun r : ℕ => (t r : ℝ)/Real.log (r : ℝ)) atTop atTop →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ((∀ᶠ r : ℕ in atTop,
              (1+ε)*Real.sqrt (2*(d+1 : ℝ)*(t r : ℝ)*Real.log (r : ℝ)) ≤
                excess (n r) r (t r)) →
            Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 1)) ∧
          ((∀ᶠ r : ℕ in atTop,
              excess (n r) r (t r) ≤
                (1-ε)*Real.sqrt (2*(d+1 : ℝ)*(t r : ℝ)*Real.log (r : ℝ))) →
            Tendsto (fun r : ℕ => euclideanWorst d r (t r) (n r)) atTop (𝓝 0)))

/-- Two unnumbered logarithmic asymptotic regimes immediately following
Corollary 2; positivity and strict upper bound make the logarithms genuine. -/
def RateRegimesTarget : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n t : ℕ → ℕ, RateSequence n t →
    ∀ θ : ℝ, 0 < θ →
      Tendsto (fun r : ℕ => rate (n r) r (t r) / Real.log (r : ℝ)) atTop (𝓝 θ) →
      (∀ᶠ r : ℕ in atTop, 0 < euclideanWorst d r (t r) (n r) ∧
          euclideanWorst d r (t r) (n r) < 1) ∧
      (θ < (d+1 : ℝ) →
        Tendsto (fun r : ℕ => Real.log (-Real.log (euclideanWorst d r (t r) (n r))) /
          Real.log (r : ℝ)) atTop (𝓝 (1-θ/(d+1 : ℝ)))) ∧
      ((d+1 : ℝ) < θ →
        Tendsto (fun r : ℕ => Real.log (1-euclideanWorst d r (t r) (n r)) /
          Real.log (r : ℝ)) atTop (𝓝 ((d+1 : ℝ)-θ)))

end Vale.Companion
