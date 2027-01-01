import Vale.Heavy
import Vale.Split

namespace Vale
open Finset

/-- A complete local transition. The test menu handles heavy traces.
Every undetected row is assigned to a child with nested cores. The
function assigning tags is defined only on undetected rows. -/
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
  classical
  obtain ⟨tests,card,mass,lt⟩ := heavyMenu T B b w Q δ qpos hw total disj low
    (fun a i x hx => (trace a i x).mpr (inside a i x hx)) one approx
  refine ⟨tests,card,mass,?_⟩
  let live := {a : Fin M // ∀ z ∈ tests, ¬ z.2 ⊆ T a z.1}
  let e := Fintype.equivFin live
  let idx (k) := (e.symm k).val
  let G a i := B i ∪ (T (idx a) i ∩ (univ \ univ.biUnion B))
  have eff (a i x) :
      x ∈ G a i ↔ x ∈ B i ∨ (H (idx a) i (P x) ∧ ∀ j, x ∉ B j) := by
    simp only [G, mem_union, mem_inter, mem_sdiff, mem_univ, true_and, trace,
      mem_biUnion, not_exists]
  obtain ⟨j,key,C,hj⟩ := lightSplit E (fun a => H (idx a)) hd
    (fun a => affine (idx a)) (fun a => rows (idx a)) (restrictExtraction E H extractCover idx)
    P positions B disj (fun a => inside (idx a)) G eff b total A D Q δ w
    hA hD pay hQ hδ hw size (fun a => lt (idx a) (e.symm a).property)
  refine ⟨j,fun a => key (e a),C,?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hj
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_,?_,?_,?_⟩
  · intro a i
    simpa only [G,idx,Equiv.symm_apply_apply] using h7 (e a) i
  · intro a i
    simpa only [idx,Equiv.symm_apply_apply] using h8 (e a) i
  · exact fun a => h9 (e a)
  · intro a a' same i
    simpa only [G,idx,Equiv.symm_apply_apply] using h10 (e a) (e a') same i
  · intro a a' diff
    simpa only [G,idx,Equiv.symm_apply_apply] using h11 (e a) (e a') diff

end Vale
