import Vale.Tests
import Vale.Metric
import Vale.Separation

namespace Vale
open Finset

/-- Passing to a subfamily preserves extraction, even for repeated tags. -/
theorem restrictExtraction {V α β I : Type*} (E : Set V) (H : α → I → V → Prop)
    (ex : ∀ K : α → I → Prop, (∀ x ∈ E, ∃ a j, K a j ∧ H a j x) →
      ∃ f : I → α, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (f j) j x)
    (t : β → α) (K : β → I → Prop) (cov : ∀ x ∈ E, ∃ a j, K a j ∧ H (t a) j x) :
    ∃ f : I → β, (∀ j, K (f j) j) ∧ ∀ x ∈ E, ∃ j, H (t (f j)) j x := by
  let Q (a : α) (j : I) := ∃ y, t y = a ∧ K y j
  have hq : ∀ x ∈ E, ∃ a j, Q a j ∧ H a j x := by
    intro x hx
    obtain ⟨a,j,ha,hc⟩ := cov x hx
    exact ⟨t a,j,⟨a,rfl,ha⟩,hc⟩
  obtain ⟨f,hf,hs⟩ := ex Q hq
  refine ⟨fun j => (hf j).choose,fun j => (hf j).choose_spec.2,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hs x hx
  exact ⟨j, by rw [(hf j).choose_spec.1]; exact hj⟩

/-- Lemma 7 in label counts, with separation expressed directly.
The same menu detects every tuple of one whole node. The stated
cardinality includes tests for all mixed gaps and coordinates.
The only approximation input is Lemma 4 at error 1/(2h). -/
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
  classical
  obtain ⟨i,ι,_,spread⟩ := separatedColumn B R (le_trans (by positivity) sep) many far
  let F (a : Fin L) := B (ι a)
  obtain ⟨tests,num,heavy,ok⟩ := fixedTests F T b W hW (fun a => low (ι a)) approx
  by_contra fail
  have missed (a : Fin L) : ∃ t, node (ι a) t ∧ ∀ z ∈ tests, ¬ z.2 ⊆ T t z.1 := by
    by_contra h
    apply fail
    refine ⟨ι a,tests,num,heavy,?_⟩
    intro t ht
    by_contra no
    exact h ⟨t,ht,fun z hz hz' => no ⟨z,hz,hz'⟩⟩
  let t a := (missed a).choose
  have upper (a : Fin L) (j) : ((F a j).card : ℝ) ≤ b j + n * W :=
    nodeUpper (B (ι a)) b W total (disj (ι a)) (low (ι a)) j
  have gap (f : Fin (n+1) → Fin L) (cov : ∀ x ∈ E, ∃ j, H (t (f j)) j x) :
      ((univ \ univ.biUnion (fun j => F (f j) j)).card : ℝ) ≤ 4 * ((n : ℝ)+1) * W := by
    apply ok f (fun j => t (f j)) (fun j => sub _ _ (missed (f j)).choose_spec.1 j)
    · intro x
      obtain ⟨j,hj⟩ := cov (P x) (positions x)
      exact ⟨j,(trace _ _ _).mpr hj⟩
    · intro z hz
      exact (missed (f z.1)).choose_spec.2 z hz
  obtain ⟨a,d,ne,close⟩ := metricPair i E (fun a => H (t a)) hd
    (fun a => affine (t a) i) (fun a => rows (t a)) (restrictExtraction E H extractCover t)
    size F b (n*W) (4 * ((n : ℝ)+1) * W) total upper gap
  exact (spread a d ne).not_ge (close.trans sep)

end Vale
