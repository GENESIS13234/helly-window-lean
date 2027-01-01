import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Task statements mirrored from the public interfaces. Intentional holes only in this module. -/
namespace Vale
open Finset

theorem nodeUpper {n N : ℕ} (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (total : ∑ i, b i = (N : ℝ))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lb : ∀ i, b i - W ≤ ((B i).card : ℝ)) (i : Fin (n+1)) :
    ((B i).card : ℝ) ≤ b i + n * W := by
  sorry

theorem gapHeavy {n N : ℕ} (U : Finset (Fin N)) (A : Fin (n+1) → Finset (Fin N))
    (cover : ∀ x ∈ U, ∃ j, x ∈ A j) :
    ∃ j, (U.card : ℝ) ≤ ((n : ℝ)+1) * ((A j ∩ U).card : ℝ) := by
  sorry

theorem pruneBucket {A Z : Type*} {M k c : ℕ}
    (node : Fin M → A → Prop) (heavy : Z → Prop) (hit : A → Z → Prop)
    (step : ∀ S : Finset (Fin M), k < S.card →
      ∃ a ∈ S, ∃ T : Finset Z, T.card ≤ c ∧ (∀ z ∈ T, heavy z) ∧
        ∀ x, node a x → ∃ z ∈ T, hit x z)
    (S : Finset (Fin M)) :
    ∃ survivors : Finset (Fin M), ∃ T : Finset Z, survivors ⊆ S ∧
      survivors.card ≤ k ∧ T.card ≤ (S.card - survivors.card) * c ∧
      (∀ z ∈ T, heavy z) ∧
      ∀ a ∈ S, a ∉ survivors → ∀ x, node a x → ∃ z ∈ T, hit x z := by
  sorry

theorem hellyBucket {V α : Type*} [Finite α] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N M C : ℕ} (E : Set V) (H : α → Fin (n+1) → V → Prop)
    (hd : Module.finrank ℝ V < n+1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (T : α → Fin (n+1) → Finset (Fin N)) (trace : ∀ a j x, x ∈ T a j ↔ H a j (P x))
    (size : (n+1)*n^n+(n+1) ≤ L)
    (B : Fin M → Fin (n+1) → Finset (Fin N)) (node : Fin M → α → Prop)
    (b : Fin (n+1) → ℝ) (W : ℝ) (hW : 0 ≤ W) (total : ∑ j, b j = (N : ℝ))
    (disj : ∀ a i j, i ≠ j → Disjoint (B a i) (B a j))
    (low : ∀ a j, b j - W ≤ ((B a j).card : ℝ))
    (sub : ∀ a t, node a t → ∀ j, B a j ⊆ T t j)
    (R : ℝ) (sep : 2 * ((n : ℝ)+1) * (n*W) + 4 * (4 * ((n : ℝ)+1) * W) ≤ R)
    (far : ∀ a d, a ≠ d → ∃ j, 2 * R < ((B a j \ B d j).card : ℝ)
        + ((B d j \ B a j).card : ℝ))
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧ 2 * ((n : ℝ)+1) * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card)
    (hne : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1))
    (B₀ : Fin (n+1) → Finset (Fin N)) (γ : ℝ) (nonneg : 0 ≤ γ)
    (margin : ∀ j, (2 * (n : ℝ) + 1) * γ < b j)
    (upper : ∀ a j, ((T a j).card : ℝ) ≤ b j + γ)
    (inner : ∀ a j, B₀ j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B₀ j).card : ℝ) ≤ γ) :
    ∃ survivors : Finset (Fin M), ∃ tests : Finset (Fin (n+1) × Finset (Fin N)),
      survivors.card ≤ L^(n+1) ∧
      tests.card ≤ (M - survivors.card) * (L^(n+1) * ((n+1)*C)) ∧
      (∀ z ∈ tests, b z.1 + W ≤ (z.2.card : ℝ)) ∧
      ∀ a, a ∉ survivors → ∀ t, node a t → ∃ z ∈ tests, z.2 ⊆ T t z.1 := by
  sorry

theorem clusterGap {α : Type*} [Fintype α] {N : ℕ} (size : Fintype.card α ≤ N)
    (U : α → α → ℝ → Prop)
    (mono : ∀ a b s t, s ≤ t → U a b s → U a b t)
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ j : ℕ, j ≤ N^2 ∧ ∀ a b, U a b (A * (A^j * R)) → U a b (A^j * R) := by
  sorry

theorem clusterNet {M N P h : ℕ} (F : Fin M → Fin h → Finset (Fin P))
    (A R : ℝ) (hA : 2 < A) (hR : 0 ≤ R)
    (C : Finset (Fin M)) (size : C.card ≤ N)
    (net : ∀ a, ∃ c ∈ C, ∀ i, ((F a i \ F c i).card : ℝ) +
      ((F c i \ F a i).card : ℝ) ≤ R) :
    ∃ (j : ℕ) (key : Fin M → Fin N), j ≤ N^2 ∧
      (∀ a b, key a = key b → ∀ i, ((F a i \ F b i).card : ℝ) +
        ((F b i \ F a i).card : ℝ) ≤ 3 * (A^j * R)) ∧
      ∀ a b, key a ≠ key b → ∃ i, (A - 2) * (A^j * R) <
        ((F a i \ F b i).card : ℝ) + ((F b i \ F a i).card : ℝ) := by
  sorry

theorem descendantInside {h P : ℕ} (B C F : Fin h → Finset (Fin P)) (H : Fin h → Fin P → Prop)
    (effective : ∀ i x, x ∈ F i ↔ x ∈ B i ∨ (H i x ∧ ∀ j, x ∉ B j))
    (grow : ∀ i, B i ⊆ C i) (apart : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (inside : ∀ i, ∀ x ∈ C i, H i x) :
    ∀ i, C i ⊆ F i := by
  sorry

theorem descendantSeparation {h P : ℕ} (F G X Y C C' : Fin h → Finset (Fin P))
    (b : Fin h → ℝ) (δ s D K A w₁ w₂ : ℝ)
    (hs : 0 < s) (hd : δ ≤ s) (hk : 0 ≤ K) (ha : 4 + (K + 2) * D < A)
    (wleft : w₁ ≤ D * s) (wright : w₂ ≤ D * s)
    (nestLeft : ∀ i, X i ⊆ C i) (nestRight : ∀ i, Y i ⊆ C' i)
    (subLeft : ∀ i, C i ⊆ F i) (subRight : ∀ i, C' i ⊆ G i)
    (loLeft : ∀ i, b i - D * s ≤ ((X i).card : ℝ))
    (loRight : ∀ i, b i - D * s ≤ ((Y i).card : ℝ))
    (hiLeft : ∀ i, ((F i).card : ℝ) ≤ b i + δ)
    (hiRight : ∀ i, ((G i).card : ℝ) ≤ b i + δ)
    (sep : ∃ i, (A - 2) * s < ((F i \ G i).card : ℝ) + ((G i \ F i).card : ℝ)) :
    ∃ i, K * max w₁ w₂ < ((C i \ C' i).card : ℝ) + ((C' i \ C i).card : ℝ) := by
  sorry

theorem splitRatio (h D A Q δ w : ℝ) (N j : ℕ)
    (hh : 1 ≤ h) (hD : 0 < D) (hA : 1 ≤ A)
    (hQ : 8 * h * D * A^(N^2) < Q) (hδ : 0 < δ) (hw : Q * δ = w) (small : j ≤ N^2) :
    let s := A^j * (4*h*δ)
    δ ≤ s ∧ 4*h*D*w ≤ Q * (D*s) ∧ D*s < w / 2 := by
  sorry

theorem clusterOfPacking {n L M P : ℕ} (F : Fin M → Fin (n+1) → Finset (Fin P))
    (A R : ℝ) (hA : 2 < A) (hR : 0 ≤ R)
    (avoid : ¬ ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < ((F (f a) i \ F (f b) i).card : ℝ) +
        ((F (f b) i \ F (f a) i).card : ℝ)) :
    ∃ (j : ℕ) (key : Fin M → Fin (L^(n+1))), j ≤ (L^(n+1))^2 ∧
      (∀ a b, key a = key b → ∀ i, ((F a i \ F b i).card : ℝ) +
        ((F b i \ F a i).card : ℝ) ≤ 3 * (A^j * (2*R))) ∧
      ∀ a b, key a ≠ key b → ∃ i, (A - 2) * (A^j * (2*R)) <
        ((F a i \ F b i).card : ℝ) + ((F b i \ F a i).card : ℝ) := by
  sorry

theorem greedyIndependent {N : ℕ} (D : Fin N → Finset (Fin N)) {d : ℝ}
    (hd : 0 ≤ d) (k : ℕ) (S : Finset (Fin N))
    (loops : ∀ x ∈ S, x ∈ D x)
    (bound : ∀ x ∈ S, ((D x).card : ℝ) ≤ d) (large : 2 * (k : ℝ) * d < (S.card : ℝ)) :
    ∃ X : Finset (Fin N), X ⊆ S ∧ X.card = k+1 ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ D x := by
  sorry

theorem coreLoss {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (F : Fin L → Fin (n + 1) → Finset (Fin N))
    (lift : ∀ f : Fin (n + 1) → Fin L, (∀ x ∈ E, ∃ j, H (f j) j x) →
      ∀ x, ∃ j, x ∈ F (f j) j)
    (a₀ : Fin L) (s : ℝ) (hs : 0 ≤ s)
    (growth : ∀ a j, ((F a j \ F a₀ j).card : ℝ) ≤ s)
    (M : Finset (Fin N))
    (exclusive : ∀ x ∈ M, ∀ j, j ≠ i → x ∉ F a₀ j)
    (loss : ∀ x ∈ M, ∃ a, x ∉ F a i) :
    (M.card : ℝ) ≤ 2 * (n : ℝ)^2 * s := by
  sorry

theorem commonSubsets {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N : ℕ} (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (F : Fin L → Fin (n + 1) → Finset (Fin N))
    (lift : ∀ f : Fin (n + 1) → Fin L, (∀ x ∈ E, ∃ j, H (f j) j x) →
      ∀ x, ∃ j, x ∈ F (f j) j)
    (B : Fin (n + 1) → Finset (Fin N))
    (old : ∀ i x, x ∈ B i → ∀ a j, x ∈ F a j ↔ j = i)
    (b : Fin (n + 1) → ℝ) (total : ∑ j, b j = (N : ℝ))
    (a₀ : Fin L) (δ s : ℝ) (hδ : 0 ≤ δ) (hs : δ ≤ s)
    (upper : ∀ j, ((F a₀ j).card : ℝ) ≤ b j + δ)
    (growth : ∀ a j, ((F a j \ F a₀ j).card : ℝ) ≤ s) :
    ∃ C : Fin (n + 1) → Finset (Fin N),
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ i, B i ⊆ C i) ∧
      (∀ a i, C i ⊆ F a i) ∧
      ∀ i, b i - ((n : ℝ) + 2 * (n : ℝ)^2) * s ≤ ((C i).card : ℝ) := by
  sorry

theorem effectiveCommonSubsets {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N : ℕ} (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (B : Fin (n + 1) → Finset (Fin N))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (inside : ∀ a i, ∀ x ∈ B i, H a i (P x))
    (F : Fin L → Fin (n + 1) → Finset (Fin N))
    (eff : ∀ a i x, x ∈ F a i ↔ x ∈ B i ∨ (H a i (P x) ∧ ∀ j, x ∉ B j))
    (b : Fin (n + 1) → ℝ) (total : ∑ j, b j = (N : ℝ))
    (a₀ : Fin L) (δ s : ℝ) (hδ : 0 ≤ δ) (hs : δ ≤ s)
    (upper : ∀ a j, ((F a j).card : ℝ) ≤ b j + δ)
    (diam : ∀ a a' j, ((F a j \ F a' j).card : ℝ) + ((F a' j \ F a j).card : ℝ) ≤ s) :
    ∃ C : Fin (n + 1) → Finset (Fin N),
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ i, B i ⊆ C i) ∧
      (∀ a i, C i ⊆ F a i) ∧ (∀ a i, ∀ x ∈ C i, H a i (P x)) ∧
      ∀ i, b i - ((n : ℝ) + 2 * (n : ℝ)^2) * s ≤ ((C i).card : ℝ) := by
  sorry

theorem moreRowsOfLt (n L : ℕ) (h : (n + 1) * n ^ n + n < L) :
    Nat.card {S : Finset (Fin L) // S.card = n + 1} >
      Nat.card (Σ T : {T : Finset (Fin L) // T.card = n}, Fin n → ↥(T.val)) := by
  sorry

theorem moreRows (n : ℕ) :
    Nat.card {S : Finset (Fin ((n + 1) * n ^ n + (n + 1))) // S.card = n + 1} >
      Nat.card (Σ T : {T : Finset (Fin ((n + 1) * n ^ n + (n + 1))) // T.card = n},
        Fin n → ↥(T.val)) := by
  sorry

theorem pigeonSwitch {n L : ℕ}
    (f : {S : Finset (Fin L) // S.card = n + 1} → Fin (n + 1) → Fin L)
    (i : Fin (n + 1)) (hsel : ∀ S j, f S j ∈ S.val)
    (hsep : ∀ S j, j ≠ i → f S j ≠ f S i) (h : (n + 1) * n ^ n + n < L) :
    ∃ S T, f S i ≠ f T i ∧ ∀ j, j ≠ i → f S j = f T j := by
  sorry

theorem extractionMargin {n N : ℕ} (b : Fin (n + 1) → ℝ) (γ : ℝ)
    (nonneg : 0 ≤ γ)
    (lower : ∀ j, (N : ℝ) / (2 * ((n : ℝ) + 1)) ≤ b j)
    (tiny : ((n : ℝ) + 1 + 2) ^ 2 * γ < (N : ℝ) / (4 * ((n : ℝ) + 1))) :
    ∀ j, (2 * (n : ℝ) + 1) * γ < b j := by
  sorry

theorem extractTransversal {α V : Type*} {n N : ℕ} (E : Set V) (ne : E.Nonempty)
    (H : α → Fin (n + 1) → V → Prop) (p : Fin N → V) (hp : ∀ l, p l ∈ E)
    (T : α → Fin (n + 1) → Finset (Fin N))
    (trace : ∀ a j l, l ∈ T a j ↔ H a j (p l))
    (B : Fin (n + 1) → Finset (Fin N))
    (b : Fin (n + 1) → ℝ) (γ : ℝ) (nonneg : 0 ≤ γ)
    (total : ∑ j, b j = (N : ℝ))
    (margin : ∀ j, (2 * (n : ℝ) + 1) * γ < b j)
    (upper : ∀ a j, ((T a j).card : ℝ) ≤ b j + γ)
    (inner : ∀ a j, B j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B j).card : ℝ) ≤ γ)
    (small : ∀ K : α → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ S : Finset (α × Fin (n + 1)), S.card ≤ n + 1 ∧
        (∀ a ∈ S, K a.1 a.2) ∧ ∀ x ∈ E, ∃ a ∈ S, H a.1 a.2 x) :
    ∀ K : α → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x := by
  sorry

theorem gapSize {n N : ℕ} (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (total : ∑ i, b i = (N : ℝ))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lb : ∀ i, b i - W ≤ ((B i).card : ℝ)) :
    ((univ \ univ.biUnion B).card : ℝ) ≤ ((n : ℝ)+1)*W := by
  sorry

theorem heavyMenu {n N C : ℕ} {α : Type*}
    (T : α → Fin (n+1) → Finset (Fin N)) (B : Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W Q δ : ℝ) (hq : 0 < Q) (scale : Q * δ = W)
    (total : ∑ j, b j = (N : ℝ))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (low : ∀ i, b i - W ≤ ((B i).card : ℝ))
    (inside : ∀ t j, B j ⊆ T t j)
    (one : 1 ≤ C)
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧
        2 * ((n : ℝ)+1) * Q * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ tests : Finset (Fin (n+1) × Finset (Fin N)), tests.card ≤ (n+1)*C ∧
      (∀ z ∈ tests, b z.1 + δ / 2 ≤ (z.2.card : ℝ)) ∧
      ∀ t, (∀ z ∈ tests, ¬ z.2 ⊆ T t z.1) → ∀ j,
        ((B j ∪ (T t j ∩ (univ \ univ.biUnion B))).card : ℝ) ≤ b j + δ := by
  sorry

theorem smallSubcover {V α : Type*} [AddCommGroup V] [Module ℝ V] [Finite α] {n : ℕ}
    (E : Set V) (H : α → Fin (n+1) → V → Prop)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1)) :
    ∀ K : α → Fin (n+1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ S : Finset (α × Fin (n+1)), S.card ≤ n+1 ∧
        (∀ a ∈ S, K a.1 a.2) ∧ ∀ x ∈ E, ∃ a ∈ S, H a.1 a.2 x := by
  sorry

theorem metricPair {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (size : (n + 1) * n ^ n + (n + 1) ≤ L)
    (F : Fin L → Fin (n + 1) → Finset (Fin N)) (b : Fin (n + 1) → ℝ)
    (v u : ℝ) (total : ∑ j, b j = (N : ℝ))
    (upper : ∀ a j, ((F a j).card : ℝ) ≤ b j + v)
    (gap : ∀ f : Fin (n + 1) → Fin L, (∀ x ∈ E, ∃ j, H (f j) j x) →
      ((univ \ univ.biUnion (fun j => F (f j) j)).card : ℝ) ≤ u) :
    ∃ a b : Fin L, a ≠ b ∧ ((F a i \ F b i).card : ℝ) + ((F b i \ F a i).card : ℝ)
      ≤ 2 * ((n : ℝ) + 1) * v + 4 * u := by
  sorry

theorem nodeStep {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L M N J : ℕ} (E : Set V) (H : Fin M → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin M → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin M, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (B : Fin (n + 1) → Finset (Fin N))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (inside : ∀ a i, ∀ x ∈ B i, H a i (P x))
    (T : Fin M → Fin (n+1) → Finset (Fin N))
    (trace : ∀ a i x, x ∈ T a i ↔ H a i (P x))
    (b : Fin (n + 1) → ℝ) (total : ∑ j, b j = (N : ℝ))
    (A D Q δ w : ℝ) (hA : 2 < A) (hD : 0 < D)
    (pay : 3 * ((n : ℝ) + 2 * (n : ℝ)^2) ≤ D)
    (hQ : 8 * ((n : ℝ)+1) * D * A^((L^(n+1))^2) < Q)
    (hδ : 0 < δ) (hw : Q * δ = w) (size : (n + 1) * n ^ n + (n + 1) ≤ L)
    (qpos : 0 < Q) (low : ∀ i, b i - w ≤ ((B i).card : ℝ))
    (one : 1 ≤ J)
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ J ∧ ∀ t i, ∃ X ∈ lib,
        X ⊆ T t i ∩ U ∧
        2 * ((n : ℝ)+1) * Q * (((T t i ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ tests : Finset (Fin (n+1) × Finset (Fin N)), tests.card ≤ (n+1)*J ∧
      (∀ z ∈ tests, b z.1 + δ/2 ≤ (z.2.card : ℝ)) ∧
      let live := {a : Fin M // ∀ z ∈ tests, ¬ z.2 ⊆ T a z.1}
      let F := fun (a : live) (i : Fin (n+1)) => B i ∪ (T a.val i ∩ (univ \ univ.biUnion B))
      ∃ (j : ℕ) (key : live → Fin (L^(n+1)))
      (C : Fin (L^(n+1)) → Fin (n+1) → Finset (Fin N)),
      let s := A^j * (4 * ((n : ℝ)+1) * δ)
      j ≤ (L^(n+1))^2 ∧ δ ≤ s ∧
      4 * ((n : ℝ)+1) * D * w ≤ Q * (D * s) ∧ D * s < w/2 ∧
      (∀ k i i', i ≠ i' → Disjoint (C k i) (C k i')) ∧
      (∀ k i, B i ⊆ C k i) ∧
      (∀ a i, C (key a) i ⊆ F a i) ∧
      (∀ a i, ∀ x ∈ C (key a) i, H a.val i (P x)) ∧
      (∀ a i, b i - D*s ≤ ((C (key a) i).card : ℝ)) ∧
      (∀ a a', key a = key a' → ∀ i, ((F a i \ F a' i).card : ℝ) +
        ((F a' i \ F a i).card : ℝ) ≤ 3*s) ∧
      ∀ a a', key a ≠ key a' → ∃ i, (A - 2)*s <
        ((F a i \ F a' i).card : ℝ) + ((F a' i \ F a i).card : ℝ) := by
  sorry

theorem normalsIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : ℕ} (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ)
    (realizes : ∀ p : Fin h → Prop, ∃ x : V, ∀ i, b i < f i x ↔ p i) :
    LinearIndependent ℝ f := by
  sorry

theorem noShatter {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {h : ℕ} (hd : Module.finrank ℝ V < h)
    (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ) :
    ∃ pattern : Fin h → Prop, ∀ x : V, ¬ ∀ i, (b i < f i x ↔ pattern i) := by
  sorry

theorem coverAfterOmissions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {h : ℕ} (hd : Module.finrank ℝ V < h)
    (f : Fin h → Module.Dual ℝ V) (b : Fin h → ℝ)
    (domain fixed : Set V) (other second : Fin h → Set V)
    (cover : ∀ x ∈ domain, ∀ i,
      x ∈ fixed ∨ x ∈ other i ∨ b i < f i x ∨ x ∈ second i) :
    ∃ p : Fin h → Prop, ∀ x ∈ domain,
      x ∈ fixed ∨ ∃ i, x ∈ other i ∨ (¬ p i ∧ b i < f i x) ∨ (p i ∧ x ∈ second i) := by
  sorry

theorem restrictExtraction {V α β I : Type*} (E : Set V) (H : α → I → V → Prop)
    (ex : ∀ K : α → I → Prop, (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : I → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (t : β → α) (K : β → I → Prop) (cov : ∀ x ∈ E, ∃ a j, K a j ∧ H (t a) j x) :
    ∃ f : I → β, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (t (f j)) j x := by
  sorry

theorem eliminateNode {V α : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L N M C : ℕ} (E : Set V) (H : α → Fin (n+1) → V → Prop)
    (hd : Module.finrank ℝ V < n+1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : α → Fin (n+1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n+1) → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (T : α → Fin (n+1) → Finset (Fin N)) (trace : ∀ a j x, x ∈ T a j ↔ H a j (P x))
    (size : (n+1)*n^n+(n+1) ≤ L) (many : L^(n+1) < M)
    (B : Fin M → Fin (n+1) → Finset (Fin N)) (node : Fin M → α → Prop)
    (b : Fin (n+1) → ℝ) (W : ℝ) (hW : 0 ≤ W) (total : ∑ j, b j = (N : ℝ))
    (disj : ∀ a i j, i ≠ j → Disjoint (B a i) (B a j))
    (low : ∀ a j, b j - W ≤ ((B a j).card : ℝ))
    (sub : ∀ a t, node a t → ∀ j, B a j ⊆ T t j)
    (R : ℝ) (sep : 2 * ((n : ℝ)+1) * (n*W) + 4 * (4 * ((n : ℝ)+1) * W) ≤ R)
    (far : ∀ a d, a ≠ d → ∃ j, 2 * R < ((B a j \ B d j).card : ℝ)
        + ((B d j \ B a j).card : ℝ))
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧ 2 * ((n : ℝ)+1) * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ a : Fin M, ∃ tests : Finset (Fin (n+1) × Finset (Fin N)),
      tests.card ≤ L^(n+1) * ((n+1)*C) ∧
      (∀ z ∈ tests, b z.1 + W ≤ (z.2.card : ℝ)) ∧
      ∀ t, node a t → ∃ z ∈ tests, z.2 ⊆ T t z.1 := by
  sorry

theorem lemma5a {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (S : Finset (Fin L)) (hs : S.card = n + 1) :
    ∃ f : Fin (n + 1) → Fin L,
      (∀ j, f j ∈ S) ∧ (∀ j, j ≠ i → f j ≠ f i) ∧ ∀ x ∈ E, ∃ j, H (f j) j x := by
  sorry

theorem lemma5b {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L : ℕ} (i : Fin (n + 1)) (E : Set V) (H : Fin L → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin L → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin L, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (size : (n + 1) * n ^ n + (n + 1) ≤ L) :
    ∃ f g : Fin (n + 1) → Fin L,
      (∀ x ∈ E, ∃ j, H (f j) j x) ∧ (∀ x ∈ E, ∃ j, H (g j) j x) ∧
      f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j ∧ f j ≠ f i ∧ f j ≠ g i := by
  sorry

theorem separatedColumn {n L M N : ℕ} (B : Fin M → Fin (n+1) → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R) (size : L^(n+1) < M)
    (far : ∀ a b, a ≠ b → ∃ j, 2*R < ((B a j \ B b j).card : ℝ) +
      ((B b j \ B a j).card : ℝ)) :
    ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < ((B (f a) i \ B (f b) i).card : ℝ) +
        ((B (f b) i \ B (f a) i).card : ℝ) := by
  sorry

theorem productNet {n L M N : ℕ} (B : Fin M → Fin (n+1) → Finset (Fin N))
    (R : ℝ) (hR : 0 ≤ R)
    (avoid : ¬ ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a b, a ≠ b → R < ((B (f a) i \ B (f b) i).card : ℝ) +
        ((B (f b) i \ B (f a) i).card : ℝ)) :
    ∃ s : Finset (Fin M), s.card ≤ L^(n+1) ∧
      ∀ a, ∃ b ∈ s, ∀ j, ((B a j \ B b j).card : ℝ) +
        ((B b j \ B a j).card : ℝ) ≤ 2*R := by
  sorry

theorem lightSplit {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n L M N : ℕ} (E : Set V) (H : Fin M → Fin (n + 1) → V → Prop)
    (hd : Module.finrank ℝ V < n + 1)
    (affine : ∀ a i, ∃ (g : Module.Dual ℝ V) (b : ℝ), ∀ x ∈ E, H a i x ↔ b < g x)
    (rows : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (extractCover : ∀ K : Fin M → Fin (n + 1) → Prop,
      (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : Fin (n + 1) → Fin M, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (P : Fin N → V) (positions : ∀ x, P x ∈ E)
    (B : Fin (n + 1) → Finset (Fin N))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (inside : ∀ a i, ∀ x ∈ B i, H a i (P x))
    (F : Fin M → Fin (n + 1) → Finset (Fin N))
    (eff : ∀ a i x, x ∈ F a i ↔ x ∈ B i ∨ (H a i (P x) ∧ ∀ j, x ∉ B j))
    (b : Fin (n + 1) → ℝ) (total : ∑ j, b j = (N : ℝ))
    (A D Q δ w : ℝ) (hA : 2 < A) (hD : 0 < D)
    (pay : 3 * ((n : ℝ) + 2 * (n : ℝ)^2) ≤ D)
    (hQ : 8 * ((n : ℝ)+1) * D * A^((L^(n+1))^2) < Q)
    (hδ : 0 < δ) (hw : Q * δ = w) (size : (n + 1) * n ^ n + (n + 1) ≤ L)
    (light : ∀ a j, ((F a j).card : ℝ) ≤ b j + δ) :
    ∃ (j : ℕ) (key : Fin M → Fin (L^(n+1)))
      (C : Fin (L^(n+1)) → Fin (n+1) → Finset (Fin N)),
      let s := A^j * (4 * ((n : ℝ)+1) * δ)
      j ≤ (L^(n+1))^2 ∧ δ ≤ s ∧
      4 * ((n : ℝ)+1) * D * w ≤ Q * (D * s) ∧ D * s < w/2 ∧
      (∀ k i i', i ≠ i' → Disjoint (C k i) (C k i')) ∧
      (∀ k i, B i ⊆ C k i) ∧
      (∀ a i, C (key a) i ⊆ F a i) ∧
      (∀ a i, ∀ x ∈ C (key a) i, H a i (P x)) ∧
      (∀ a i, b i - D*s ≤ ((C (key a) i).card : ℝ)) ∧
      (∀ a a', key a = key a' → ∀ i, ((F a i \ F a' i).card : ℝ) +
        ((F a' i \ F a i).card : ℝ) ≤ 3*s) ∧
      ∀ a a', key a ≠ key a' → ∃ i, (A - 2)*s <
        ((F a i \ F a' i).card : ℝ) + ((F a' i \ F a i).card : ℝ) := by
  sorry

theorem fixedTests {n L N C : ℕ} {α : Type*}
    (F : Fin L → Fin (n+1) → Finset (Fin N))
    (T : α → Fin (n+1) → Finset (Fin N))
    (b : Fin (n+1) → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (low : ∀ a j, b j - W ≤ ((F a j).card : ℝ))
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ C ∧ ∀ t j, ∃ X ∈ lib,
        X ⊆ T t j ∩ U ∧ 2 * ((n : ℝ)+1) * (((T t j ∩ U).card : ℝ) - X.card) ≤ U.card) :
    ∃ tests : Finset (Fin (n+1) × Finset (Fin N)),
      tests.card ≤ L^(n+1) * ((n+1)*C) ∧
      (∀ z ∈ tests, b z.1 + W ≤ (z.2.card : ℝ)) ∧
      ∀ (f : Fin (n+1) → Fin L) (t : Fin (n+1) → α),
        (∀ j, F (f j) j ⊆ T (t j) j) →
        (∀ x, ∃ j, x ∈ T (t j) j) →
        (∀ z ∈ tests, ¬ z.2 ⊆ T (t z.1) z.1) →
        ((univ \ univ.biUnion (fun j => F (f j) j)).card : ℝ) ≤ 4 * ((n : ℝ)+1) * W := by
  sorry

theorem incomingBound {M D k B : ℕ}
    (roots : Finset (Fin M)) (parent : Fin M → Fin M)
    (bucket : Fin M → ℕ) (survive : ℕ → Finset (Fin M))
    (kept : ∀ p, p ∉ roots → parent p ∈ survive (bucket (parent p)))
    (scarce : ∀ d, (survive d).card ≤ k)
    (fan : ∀ p, (univ.filter (fun x => x ∉ roots ∧ parent x = p)).card ≤ B)
    (j : ℕ) (S : Finset (Fin M))
    (window : ∀ x ∈ S, x ∉ roots → bucket (parent x) < j ∧ j ≤ bucket (parent x) + D) :
    S.card ≤ roots.card + D * k * B := by
  sorry

theorem dyadicTraffic {M D k B : ℕ}
    (roots : Finset (Fin M)) (parent : Fin M → Fin M)
    (bucket : Fin M → ℕ) (survive : ℕ → Finset (Fin M))
    (kept : ∀ p, p ∉ roots → parent p ∈ survive (bucket (parent p)))
    (scarce : ∀ d, (survive d).card ≤ k)
    (fan : ∀ p, (univ.filter (fun x => x ∉ roots ∧ parent x = p)).card ≤ B)
    (w : Fin M → ℝ) (ε c : ℝ) (last : ℕ)
    (positive : ∀ x, 0 < w x) (cut : 1 ≤ 2^D * c)
    (threshold : 1 < 2^(last+1) * ε ∧ 2^last * ε ≤ 1)
    (split : ∀ x, x ∉ roots → ε < w (parent x) ∧
      1 < 2^(bucket (parent x)+1) * w (parent x) ∧
      2^(bucket (parent x)) * w (parent x) ≤ 1 ∧
      c * w (parent x) ≤ w x ∧ 2 * w x ≤ w (parent x)) :
    (∀ j : ℕ, (univ.filter (fun x => ε < w x ∧
      1 < 2^(j+1) * w x ∧ 2^j * w x ≤ 1)).card ≤ roots.card + D * k * B) ∧
    (univ.filter (fun x => w x ≤ ε)).card ≤ roots.card + (D+1) * k * B := by
  sorry

theorem worstSuccessExists {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V)
    (ne : E.Nonempty) (r t : ℕ) (hr : 0 < r) :
    ∃ bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r),
    (∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y}) ∧
    ∃ p : ℕ → ℝ, ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n) := by
  sorry

theorem appendFailure {V : Type*} [AddCommGroup V] [Module ℝ V] {h r t : ℕ}
    (E : Set V) (ne : E.Nonempty)
    (hr : h < r)
    (helly : ∀ C : Fin r → Set V, (∀ a, Convex ℝ (C a)) →
      (¬ ∃ x ∈ E, ∀ a, x ∈ C a) →
      ∃ W : Finset (Fin r), W.card ≤ h ∧ ¬ ∃ x ∈ E, ∀ a ∈ W, x ∈ C a)
    (bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r))
    (fails : ∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℕ → ℝ)
    (worst : ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n))
    (n k : ℕ) :
    (1 - p n) * (1 - (h : ℝ) / r) ^ k ≤ 1 - p (n + k) := by
  sorry

theorem widthLower {V : Type*} [AddCommGroup V] [Module ℝ V] {h r t : ℕ}
    (E : Set V) (ne : E.Nonempty)
    (hr : h < r)
    (helly : ∀ C : Fin r → Set V, (∀ a, Convex ℝ (C a)) →
      (¬ ∃ x ∈ E, ∀ a, x ∈ C a) →
      ∃ W : Finset (Fin r), W.card ≤ h ∧ ¬ ∃ x ∈ E, ∀ a ∈ W, x ∈ C a)
    (bad : ∀ n : ℕ, (Fin n → ↥E) → Finset (Fin n → Fin r))
    (fails : ∀ n P c, c ∈ bad n P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
      ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℕ → ℝ)
    (worst : ∀ n, IsGreatest {q : ℝ | ∃ P, q = ((bad n P).card : ℝ) / (r : ℝ) ^ n}
      (1 - p n))
    (hh : 0 < h) (ρ₁ ρ₂ : ℝ) (first : 0 < ρ₁) (inc : ρ₁ < ρ₂)
    (n₁ n₂ : ℕ) (q₁ : IsLeast {m : ℕ | 0 < m ∧ ρ₁ ≤ p m} n₁)
    (q₂ : IsLeast {m : ℕ | 0 < m ∧ ρ₂ ≤ p m} n₂) :
    ((ρ₂ - ρ₁) / h) * r - 1 < (n₂ : ℝ) - n₁ := by
  sorry

theorem witnessIntersection {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) (D : Finset (Fin n)) :
    (∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}) ↔
      ∃ i, ∀ c, ∃ a, a ∉ D ∧ colour a = c ∧ site a = i := by
  sorry

theorem witnessDepth {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) :
    IsLeast {m : ℕ | ∃ D : Finset (Fin n), D.card = m ∧
      ¬ ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}}
      (∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
        (univ.filter (fun a => site a = i ∧ colour a = c)).card)) := by
  sorry

theorem witnessTolerance {V : Type*} [AddCommGroup V] [Module ℝ V] {h r n : ℕ}
    (E : Set V) (C : Fin h → Set V) (z : Fin h → V)
    (hc : ∀ i, Convex ℝ (C i)) (miss : ¬ ∃ x ∈ E, ∀ i, x ∈ C i)
    (hz : ∀ i, z i ∈ E) (others : ∀ i j, i ≠ j → z i ∈ C j)
    (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)) (t : ℕ) :
    (∀ D : Finset (Fin n), D.card ≤ t →
      ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}) ↔
      t < ∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
        (univ.filter (fun a => site a = i ∧ colour a = c)).card) := by
  sorry

theorem witnessSites {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (E : Set V) (positive : 0 < h)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h) :
    ∃ (C : Fin h → Set V) (z : Fin h → V),
      (∀ i, Convex ℝ (C i)) ∧ (¬ ∃ x ∈ E, ∀ i, x ∈ C i) ∧
      (∀ i, z i ∈ E) ∧ (∀ i j, i ≠ j → z i ∈ C j) ∧ Function.Injective z := by
  sorry

theorem hellyWitnessDepth {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (E : Set V) (nonempty : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h) :
    ∃ z : Fin h → V, Function.Injective z ∧ (∀ i, z i ∈ E) ∧
      ∀ (n r : ℕ) (site : Fin n → Fin h) (colour : Fin n → Fin (r+1)),
        IsLeast {m : ℕ | ∃ D : Finset (Fin n), D.card = m ∧
          ¬ ∃ x ∈ E, ∀ c, x ∈ convexHull ℝ {y | ∃ a, a ∉ D ∧ colour a = c ∧ z (site a) = y}}
          (∑ i : Fin h, univ.inf' univ_nonempty (fun c : Fin (r+1) =>
            (univ.filter (fun a => site a = i ∧ colour a = c)).card)) := by
  sorry

end Vale
