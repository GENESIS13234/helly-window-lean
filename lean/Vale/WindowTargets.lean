import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Vale.Width
import Vale.Helly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Exact mathematical targets of the three main theorems of the revised window
paper. The names ending in Target are propositions, not proof declarations.
No target is weakened to a conditional or a finite-case check. Natural counts
are cast to ℝ only for masses, rates, and inequalities.
-/
namespace Vale
open Finset

/-- The restricted Helly number is the least positive certificate bound.
For nonempty E, the least bound in the paper is necessarily positive. -/
def RestrictedHelly {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (h : ℕ) : Prop :=
  IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h

/-- One shared budget over labelled positions. For each deletion the
point in E may be different. Uniform iid colours are the counting measure
on ALL r^n colour functions, with no balancing requirement. -/
def WindowFail {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) {n r : ℕ} (t : ℕ) (P : Fin n → ↥E) (colour : Fin n → Fin r) : Prop :=
  ∃ D : Finset (Fin n), D.card ≤ t ∧
    ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ
      {y | ∃ j, j ∉ D ∧ colour j = a ∧ (P j).val = y}

noncomputable def windowBad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t n : ℕ) (P : Fin n → ↥E) : Finset (Fin n → Fin r) := by
  classical exact univ.filter (WindowFail E t P)

noncomputable def windowWorst {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t n : ℕ) : ℝ := by
  classical
  exact 1 - (Nat.findGreatest (fun k => ∃ P, (windowBad E r t n P).card = k) (r^n) : ℝ) /
    (r : ℝ)^n

theorem windowBad_spec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t n : ℕ) (P : Fin n → ↥E) (c : Fin n → Fin r) :
    c ∈ windowBad E r t n P ↔ WindowFail E t P c := by
  classical simp [windowBad]

theorem windowWorst_spec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) (r t n : ℕ) (hr : 0 < r) :
    IsGreatest {q : ℝ | ∃ P, q = ((windowBad E r t n P).card : ℝ) / (r : ℝ)^n}
      (1 - windowWorst E r t n) := by
  classical
  let hit (k : ℕ) := ∃ P, (windowBad E r t n P).card = k
  let top := Nat.findGreatest hit (r^n)
  have bound (P) : (windowBad E r t n P).card ≤ r^n := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (windowBad E r t n P).card_le_univ
  obtain ⟨x,hx⟩ := ne
  let P₀ : Fin n → ↥E := fun _ => ⟨x,hx⟩
  have best : hit top := Nat.findGreatest_spec (bound P₀)
    (show hit _ from ⟨P₀,rfl⟩)
  change IsGreatest _ (1 - (1 - (top : ℝ)/(r : ℝ)^n))
  rw [sub_sub_cancel]
  constructor
  · obtain ⟨P,hP⟩ := best
    exact ⟨P, by rw [hP]⟩
  · rintro q ⟨P,rfl⟩
    have le : (windowBad E r t n P).card ≤ top :=
      Nat.le_findGreatest (bound P) (show hit _ from ⟨P,rfl⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le)
      (pow_nonneg (Nat.cast_pos.mpr hr).le _)

/-- Quantile is the least POSITIVE label count attaining success ρ. -/
def WindowQuantile {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (r t : ℕ) (ρ : ℝ) (q : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ρ ≤ windowWorst E r t n} q

noncomputable def windowRate (h t r n : ℕ) : ℝ :=
  (r : ℝ) * Real.rpow ((n : ℝ)/(r : ℝ)) ((t : ℝ)/(h : ℝ)) *
  Real.exp (-((n : ℝ)/(r : ℝ))/(h : ℝ))

noncomputable def windowCenter (h t r : ℕ) : ℝ :=
  (h : ℝ)*(r : ℝ)*Real.log (r : ℝ) +
  (t : ℝ)*(r : ℝ)*Real.log (Real.log (r : ℝ))

/-- Claim 1: the uniform O(r) location and Θ(r) separation, including
attainment of the quantiles. Constants depend only on h,t,ρ (or both ρ).
We use an explicit eventual-integer inequality equivalent to asymptotic O. -/
def WindowTheorem1Target : Prop :=
  (∀ (h t : ℕ) (ρ : ℝ), 0 < h → 0 < ρ → ρ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r : ℕ, r₀ ≤ r →
      ∃ q : ℕ, WindowQuantile E r t ρ q ∧
        |(q : ℝ)-windowCenter h t r| ≤ C*r) ∧
  (∀ (h t : ℕ) (ρ₁ ρ₂ : ℝ), 0 < h → 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r : ℕ, r₀ ≤ r →
      ∃ q₁ q₂ : ℕ, WindowQuantile E r t ρ₁ q₁ ∧ WindowQuantile E r t ρ₂ q₂ ∧
        c*r ≤ (q₂ : ℝ)-q₁ ∧ (q₂ : ℝ)-q₁ ≤ C*r)

/-- Claim 2: three uniform inequalities and matching logarithmic-success
rate for R ≥ 1. Positivity is explicit to avoid Lean's totalized log 0. -/
def WindowTheorem2Target : Prop :=
  ∀ h t : ℕ, 0 < h →
    ∃ m₀ C c c' : ℝ, 0 < m₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n : ℝ)/r →
        let p := windowWorst E r t n
        let R := windowRate h t r n
        0 < p ∧ 1-p ≤ C*R ∧ - Real.log p ≤ C*R ∧
        ((n : ℝ)/r ≤ (r : ℝ) → (1-Real.exp (-c*R))^h ≤ 1-p) ∧
        (1 ≤ R → c'*R ≤ -Real.log p)

/-- Affine caps can be zero-normal full/empty caps; this predicate is
on actual points of E, not just the list of labels. -/
def IsWindowCap {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    (A : V → Prop) : Prop :=
  ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, A x ↔ b < g x

/-- Claim 3: constants only in h, independent of ambient dimension, E,
input size, weights, and epsilon. Family of test lists indexed by j is
limited to 2^j ε ≤ 1. Cardinal of a multiset list can be reduced to a finite set. -/
def WindowTheorem3Target : Prop :=
  ∀ h : ℕ, 0 < h →
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ (N : ℕ), 0 < N →
      ∀ (P : Fin N → ↥E) (b : Fin h → ℝ) (ε : ℝ),
        (∑ i, b i = 1) → (∀ i, 1/(2*(h : ℝ)) ≤ b i) →
        0 < ε → ε < 1 →
        ∃ (final : Finset (Fin h × Finset (Fin N)))
          (layer : ℕ → Finset (Fin h × Finset (Fin N))),
          final.card ≤ C ∧
          (∀ z ∈ final, b z.1 - ε ≤ (z.2.card : ℝ)/N) ∧
          (∀ j : ℕ, (2:ℝ)^j*ε ≤ 1 → (layer j).card ≤ C ∧
            ∀ z ∈ layer j, b z.1 + c*(2:ℝ)^j*ε ≤ (z.2.card : ℝ)/N) ∧
          ∀ H : Fin h → V → Prop, (∀ i, IsWindowCap E (H i)) →
            (∀ x ∈ E, ∃ i, H i x) →
            (∃ z ∈ final, ∀ a ∈ z.2, H z.1 (P a).val) ∨
            ∃ j : ℕ, (2:ℝ)^j*ε ≤ 1 ∧
              ∃ z ∈ layer j, ∀ a ∈ z.2, H z.1 (P a).val

end Vale
