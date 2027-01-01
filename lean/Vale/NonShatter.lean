import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The dimension obstruction used in the recombination argument.
A tag is present at a point exactly when its strict inequality holds.
The complementary outcome includes equality.
-/

namespace Vale

/-- Any family of strict affine halfspaces that realizes every pattern
has linearly independent normal functionals. A nonzero dependence would
separate its positive and negative supports in incompatible directions. -/
theorem normalsIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : ℕ} (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ)
    (realizes : ∀ p : Fin h → Prop, ∃ x : V, ∀ i, b i < f i x ↔ p i) :
    LinearIndependent ℝ f := by
  by_contra hdep
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨x, hx⟩ := realizes (fun i => 0 < c i)
  obtain ⟨y, hy⟩ := realizes (fun i => c i < 0)
  have pos (i : Fin h) (hi : c i ≠ 0) : 0 < c i * (f i x - f i y) := by
    rcases lt_or_gt_of_ne hi with hn | hp
    · have hxb : f i x ≤ b i := le_of_not_gt (mt (hx i).mp (not_lt_of_ge hn.le))
      exact mul_pos_of_neg_of_neg hn (sub_neg.mpr (hxb.trans_lt ((hy i).mpr hn)))
    · have hyb : f i y ≤ b i := le_of_not_gt (mt (hy i).mp (not_lt_of_ge hp.le))
      exact mul_pos hp (sub_pos.mpr (hyb.trans_lt ((hx i).mpr hp)))
  have hpos : 0 < ∑ i, c i * (f i x - f i y) := by
    refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ _, pos j hj⟩
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    · exact (pos i hi).le
  have hz := congrArg (fun g : Module.Dual ℝ V => g (x - y)) hc
  have hsum : ∑ i, c i * f i (x - y) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] using hz
  apply hpos.ne'
  simpa only [map_sub] using hsum

/-- The dimension obstruction in Lemma 5. The thresholds are arbitrary,
and the normals may be zero or repeated. -/
theorem noShatter {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {h : ℕ} (hd : Module.finrank ℝ V < h)
    (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ) :
    ∃ pattern : Fin h → Prop, ∀ x : V, ¬ ∀ i, (b i < f i x ↔ pattern i) := by
  by_contra hall
  have realizes (p : Fin h → Prop) : ∃ x : V, ∀ i, b i < f i x ↔ p i := by
    by_contra hn
    exact hall ⟨p, fun x hx => hn ⟨x, hx⟩⟩
  apply hd.not_ge
  simpa only [Fintype.card_fin, Subspace.dual_finrank_eq] using
    (normalsIndependent f b realizes).fintype_card_le_finrank

/-- At each time, the common caps, the other caps at that time, and
the two distinguished caps cover the domain. If there are more times
than dimensions and the first distinguished caps are strict affine
halfspaces, one can omit exactly one distinguished cap at each time
so the union of all retained caps still covers the domain.

Here `p i` means omit the strict halfspace and keep `second i`. No
regularity assumption on the domain or on the other caps is required. -/
theorem coverAfterOmissions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {h : ℕ} (hd : Module.finrank ℝ V < h)
    (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ)
    (domain fixed : Set V) (other second : Fin h → Set V)
    (cover : ∀ x ∈ domain, ∀ i,
      x ∈ fixed ∨ x ∈ other i ∨ b i < f i x ∨ x ∈ second i) :
    ∃ p : Fin h → Prop, ∀ x ∈ domain,
      x ∈ fixed ∨ ∃ i, x ∈ other i ∨ (¬ p i ∧ b i < f i x) ∨ (p i ∧ x ∈ second i) := by
  obtain ⟨p, missing⟩ := noShatter hd f b
  refine ⟨p, ?_⟩
  intro x hx
  by_contra hn
  apply missing x
  intro i
  constructor
  · intro hfirst
    by_contra hp
    exact hn (.inr ⟨i, .inr (.inl ⟨hp, hfirst⟩)⟩)
  · intro hp
    rcases cover x hx i with hcommon | hother | hfirst | hsecond
    · exact (hn (.inl hcommon)).elim
    · exact (hn (.inr ⟨i, .inl hother⟩)).elim
    · exact hfirst
    · exact (hn (.inr ⟨i, .inr (.inr ⟨hp, hsecond⟩)⟩)).elim

end Vale
