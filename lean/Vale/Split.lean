import Vale.Core
import Vale.Cluster
import Vale.Prune

/-!
Complete split of the light rows at one node of Section 4. The old cores
are B. The output assigns a key to every retained row and one disjoint
family of enlarged cores to each occupied key. Masses are in label counts.
-/

namespace Vale
open Finset

/-- The split from effective labels to child nodes. The input consists
of light rows only. A child has scale D s, strictly less than w/2.
Only the displayed lower bound on D and strict positivity are needed.
The manuscript's D = 3((h−1)+2h²) is sufficient. -/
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
  classical
  let R := 2 * ((n : ℝ) + 1) * δ
  have pack : ¬ ∃ (i : Fin (n+1)) (f : Fin L → Fin M), Function.Injective f ∧
      ∀ a a', a ≠ a' → R < ((F (f a) i \ F (f a') i).card : ℝ) +
        ((F (f a') i \ F (f a) i).card : ℝ) := by
    rintro ⟨i, f, _, far⟩
    have gap (g : Fin (n+1) → Fin L) (cov : ∀ x ∈ E, ∃ j, H (f (g j)) j x) :
        ((univ \ univ.biUnion (fun j => F (f (g j)) j)).card : ℝ) ≤ 0 := by
      have all : univ ⊆ univ.biUnion (fun j => F (f (g j)) j) := by
        intro x _
        by_cases live : ∃ j, x ∈ B j
        · obtain ⟨j, hj⟩ := live
          exact mem_biUnion.mpr ⟨j, mem_univ _, (eff _ _ _).mpr (.inl hj)⟩
        · obtain ⟨j, hj⟩ := cov (P x) (positions x)
          exact mem_biUnion.mpr ⟨j, mem_univ _,
            (eff _ _ _).mpr (.inr ⟨hj, fun k hk => live ⟨k, hk⟩⟩)⟩
      rw [sdiff_eq_empty_iff_subset.mpr all, card_empty, Nat.cast_zero]
    obtain ⟨a, a', ne, close⟩ := metricPair i E (fun x => H (f x)) hd
      (fun x => affine (f x) i) (fun x => rows (f x)) (restrictExtraction E H extractCover f)
      size (fun x => F (f x)) b δ 0 total (fun x => light (f x)) gap
    exact (far a a' ne).not_ge (by simpa only [R, mul_zero, add_zero] using close)
  have rad : 2*R = 4 * ((n : ℝ)+1) * δ := by unfold R; ring
  obtain ⟨j, key, small, near, far⟩ :=
    clusterOfPacking F A R hA (by unfold R; positivity) pack
  rw [rad] at near far
  let s := A^j * (4 * ((n : ℝ)+1) * δ)
  have hh : 1 ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨low, ratio, shrink⟩ := splitRatio _ _ _ _ _ _ _ _ hh hD (by linarith only [hA] : 1 ≤ A)
    hQ hδ hw small
  change δ ≤ s at low
  have pos : 0 < s := hδ.trans_le low
  have budget : ((n : ℝ) + 2 * (n : ℝ)^2) * (3*s) ≤ D*s := by
    linarith only [mul_le_mul_of_nonneg_right pay pos.le]
  have group (k : Fin (L^(n+1))) : ∃ U : Fin (n+1) → Finset (Fin N),
      (∀ i i', i ≠ i' → Disjoint (U i) (U i')) ∧ (∀ i, B i ⊆ U i) ∧
      ∀ a, key a = k → ∀ i, U i ⊆ F a i ∧
        (∀ x ∈ U i, H a i (P x)) ∧ b i - D*s ≤ ((U i).card : ℝ) := by
    by_cases occ : ∃ a, key a = k
    · obtain ⟨a₀, hk⟩ := occ
      -- Restrict without reindexing. Repeated copies of one member
      -- fill the unused tags and leave the original group unchanged.
      let t (a : Fin M) := if key a = k then a else a₀
      have toKey (a) : key (t a) = k := by
        dsimp [t]
        split
        · assumption
        · exact hk
      obtain ⟨U, apart, grow, incl, cap, mass⟩ := effectiveCommonSubsets E
        (fun a => H (t a)) hd (fun a => affine (t a)) (fun a => rows (t a))
        (restrictExtraction E H extractCover t) P positions B disj (fun a => inside (t a))
        (fun a => F (t a)) (fun a => eff (t a)) b total a₀ δ (3*s) hδ.le
        (by linarith only [pos, low]) (fun a => light (t a))
        (fun a a' => near _ _ ((toKey a).trans (toKey a').symm))
      refine ⟨U, apart, grow, ?_⟩
      intro a ha i
      have self : t a = a := by simp [t, ha]
      have hsub : U i ⊆ F (t a) i := incl a i
      have hcap : ∀ x ∈ U i, H (t a) i (P x) := cap a i
      rw [self] at hsub hcap
      exact ⟨hsub, hcap, (sub_le_sub_left budget (b i)).trans (mass i)⟩
    · exact ⟨B, disj, fun _ => Subset.rfl, fun a ha => (occ ⟨a, ha⟩).elim⟩
  refine ⟨j, key, fun k => (group k).choose, small, low, ratio, shrink,
    fun k => (group k).choose_spec.1, fun k => (group k).choose_spec.2.1, ?_, ?_, ?_, near, far⟩
  · exact fun a i => ((group (key a)).choose_spec.2.2 a rfl i).1
  · exact fun a i => ((group (key a)).choose_spec.2.2 a rfl i).2.1
  · exact fun a i => ((group (key a)).choose_spec.2.2 a rfl i).2.2

end Vale
