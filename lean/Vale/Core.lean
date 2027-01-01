import Vale.Recombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Common subsets (Lemma 6). All masses are measured in label counts,
so b, δ and s here are N times the paper's normalized quantities.
The proof uses only changes in the other h - 1 coordinates.
-/

namespace Vale
open Finset

/-- A directed conflict graph with a loop at every vertex and outdegree
at most d. Any set of more than 2kd vertices contains k+1 vertices
with no off-diagonal conflicts, in either direction. -/
theorem greedyIndependent {N : ℕ} (D : Fin N → Finset (Fin N)) {d : ℝ}
    (hd : 0 ≤ d) (k : ℕ) (S : Finset (Fin N))
    (loops : ∀ x ∈ S, x ∈ D x)
    (bound : ∀ x ∈ S, ((D x).card : ℝ) ≤ d) (large : 2 * (k : ℝ) * d < (S.card : ℝ)) :
    ∃ X : Finset (Fin N), X ⊆ S ∧ X.card = k+1 ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ D x := by
  have ne : S.Nonempty := by
    apply card_pos.mp
    have hp : 0 < (S.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hd) large
    exact_mod_cast hp
  induction k generalizing S with
  | zero =>
    obtain ⟨x, hx⟩ := ne
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
  | succ k ih =>
    let inc (x : Fin N) := S.filter (fun y => x ∈ D y)
    let out (x : Fin N) := S.filter (fun y => y ∈ D x)
    have total : ∑ x ∈ S, (inc x).card ≤ ∑ x ∈ S, (out x).card := by
      simp only [inc, out, card_filter]
      exact le_of_eq sum_comm
    obtain ⟨x, hx, hdeg⟩ := exists_le_of_sum_le ne total
    have subout : out x ⊆ D x := fun _ hz => (mem_filter.mp hz).2
    have cost : ((D x ∪ inc x).card : ℝ) ≤ 2 * d := by
      have hnat : (D x ∪ inc x).card ≤ (D x).card + (D x).card :=
        le_trans (card_union_le _ _) (Nat.add_le_add_left (hdeg.trans (card_le_card subout)) _)
      have hreal : ((D x ∪ inc x).card : ℝ) ≤ ((D x).card : ℝ) + ((D x).card : ℝ) := by
        exact_mod_cast hnat
      linarith only [bound x hx, hreal]
    let T := S \ (D x ∪ inc x)
    have sub : T ⊆ S := fun _ ht => (mem_sdiff.mp ht).1
    have large' : 2 * (k : ℝ) * d < (T.card : ℝ) := by
      have hnat : S.card ≤ T.card + (D x ∪ inc x).card := by
        dsimp [T]
        rw [card_sdiff_add_card]
        exact card_le_card subset_union_left
      have hreal : (S.card : ℝ) ≤ (T.card : ℝ) + ((D x ∪ inc x).card : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_succ] at large
      linarith only [large, cost, hreal]
    have ne' : T.Nonempty := by
      apply card_pos.mp
      have hp : 0 < (T.card : ℝ) :=
        lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hd) large'
      exact_mod_cast hp
    obtain ⟨X, hX, hsize, indep⟩ := ih T (fun y hy => loops y (sub hy))
      (fun y hy => bound y (sub hy)) large' ne'
    have away (y : Fin N) (hy : y ∈ X) : y ∉ D x ∧ x ∉ D y := by
      have outxy := (mem_sdiff.mp (hX hy)).2
      exact ⟨fun hp => outxy (mem_union.mpr (.inl hp)),
        fun hp => outxy (mem_union.mpr (.inr (mem_filter.mpr ⟨sub (hX hy), hp⟩)))⟩
    have xaway : x ∉ X := fun hm => (away x hm).1 (loops x hx)
    refine ⟨insert x X, insert_subset_iff.mpr ⟨hx, hX.trans sub⟩,
      by rw [card_insert_of_notMem xaway, hsize], ?_⟩
    intro z hz y hy hzy
    rcases mem_insert.mp hz with rfl | hzX
    · rcases mem_insert.mp hy with rfl | hy
      · exact (hzy rfl).elim
      · exact (away y hy).1
    · rcases mem_insert.mp hy with rfl | hy
      · exact (away z hzX).2
      · exact indep z hzX y hy hzy

/-- Given one coordinate i, T consists of the labels absent from all
the other coordinates in a reference row. Among these labels, at most
2n²s are missing from the i-set in any row, where n = h - 1. -/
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
  classical
  have hw (x : Fin N) : ∃ a, x ∈ M → x ∉ F a i := by
    by_cases hx : x ∈ M
    · obtain ⟨a, ha⟩ := loss x hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun h => (hx h).elim⟩
  let w (x : Fin N) := Classical.choose (hw x)
  have away (x : Fin N) (hx : x ∈ M) : x ∉ F (w x) i := Classical.choose_spec (hw x) hx
  let J := (univ : Finset (Fin (n + 1))).erase i
  let D (x : Fin N) := J.biUnion (fun j => F (w x) j \ F a₀ j)
  have hit (x y : Fin N) (hy : y ∈ M) (j : Fin (n + 1)) (hj : j ≠ i)
      (hh : y ∈ F (w x) j) : y ∈ D x :=
    mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩,
      mem_sdiff.mpr ⟨hh, exclusive y hy j hj⟩⟩
  have loops (x : Fin N) (hx : x ∈ M) : x ∈ D x := by
    obtain ⟨j, hj⟩ := lift (fun _ => w x) (rows (w x)) x
    exact hit x x hx j (fun e => away x hx (e ▸ hj)) hj
  have bound (x : Fin N) (_ : x ∈ M) : ((D x).card : ℝ) ≤ (n : ℝ) * s := by
    have hcard : J.card = n := by
      dsimp [J]
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    calc
      _ ≤ ((∑ j ∈ J, (F (w x) j \ F a₀ j).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr card_biUnion_le
      _ = ∑ j ∈ J, ((F (w x) j \ F a₀ j).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _j ∈ J, s := sum_le_sum (fun j _ => growth (w x) j)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  by_contra! many
  have large : 2 * (n : ℝ) * ((n : ℝ) * s) < (M.card : ℝ) := by
    linarith only [many]
  obtain ⟨X, sub, size, indep⟩ := greedyIndependent D (mul_nonneg (Nat.cast_nonneg n) hs)
    n M loops bound large
  have winj : Set.InjOn w ↑X := by
    intro x hx y hy e
    by_contra ne
    apply indep x hx y hy ne
    have eq : D x = D y := by dsimp [D]; rw [e]
    exact eq.symm ▸ loops y (sub hy)
  have nrows : (X.image w).card = n + 1 := (card_image_of_injOn winj).trans size
  obtain ⟨f, select, unique, cov⟩ := lemma5a i E H hd affine rows extractCover (X.image w) nrows
  obtain ⟨x, hx, hwx⟩ := mem_image.mp (select i)
  obtain ⟨j, hj⟩ := lift f cov x
  by_cases hji : j = i
  · subst j
    rw [← hwx] at hj
    exact away x (sub hx) hj
  · obtain ⟨y, hy, hwy⟩ := mem_image.mp (select j)
    have ne : y ≠ x := fun e => unique j hji (hwy.symm.trans ((congrArg w e).trans hwx))
    rw [← hwy] at hj
    exact indep y hy x hx ne (hit y x (sub hx) j hji hj)

/-- Lemma 6 in counts, with the improved constant n + 2n² for h = n+1.
It suffices to bound each one-sided gain over a single reference row.
Every covering transversal must cover the labels through its assigned sets.
The old cores are exclusive in every row. -/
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
  classical
  let U (i : Fin (n + 1)) := (univ.erase i).biUnion (F a₀)
  let T (i : Fin (n + 1)) := univ \ U i
  let M (i : Fin (n + 1)) := (T i).filter (fun x => ∃ a, x ∉ F a i)
  let C (i : Fin (n + 1)) := T i \ M i
  have exclusive (i : Fin (n + 1)) (x : Fin N) (hx : x ∈ T i) (j) (hj : j ≠ i) :
      x ∉ F a₀ j := fun hit =>
    (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hit⟩)
  have common (a : Fin L) (i) : C i ⊆ F a i := by
    intro x hx
    obtain ⟨ht, hm⟩ := mem_sdiff.mp hx
    by_contra hn
    exact hm (mem_filter.mpr ⟨ht, a, hn⟩)
  refine ⟨C, ?_, ?_, common, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact exclusive j x (mem_sdiff.mp hj).1 i hij (common a₀ i hi)
  · intro i x hx
    apply mem_sdiff.mpr
    constructor
    · refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hu
      obtain ⟨j, hj, hit⟩ := mem_biUnion.mp hu
      exact (mem_erase.mp hj).1 ((old i x hx a₀ j).mp hit)
    · intro hm
      obtain ⟨a, ha⟩ := (mem_filter.mp hm).2
      exact ha ((old i x hx a i).mpr rfl)
  · intro i
    have loss : ((M i).card : ℝ) ≤ 2 * (n : ℝ)^2 * s :=
      coreLoss i E H hd (fun a => affine a i) rows extractCover F lift a₀ s
        (hδ.trans hs) growth (M i)
        (fun x hx => exclusive i x (mem_filter.mp hx).1)
        (fun _ hx => (mem_filter.mp hx).2)
    have rest : ((U i).card : ℝ) ≤ (N : ℝ) + (n : ℝ) * δ - b i := by
      calc
        _ ≤ ((∑ j ∈ univ.erase i, (F a₀ j).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
        _ ≤ ∑ j ∈ univ.erase i, (b j + δ) := by
          rw [Nat.cast_sum]
          exact sum_le_sum (fun j _ => upper j)
        _ = _ := by
          rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib, total, sum_const,
            card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
    have htnat : (T i).card + (U i).card = N := by
      dsimp [T]
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    have hcnat : (C i).card + (M i).card = (T i).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have ht : ((T i).card : ℝ) + ((U i).card : ℝ) = (N : ℝ) := by exact_mod_cast htnat
    have hc : ((C i).card : ℝ) + ((M i).card : ℝ) = ((T i).card : ℝ) := by
      exact_mod_cast hcnat
    linarith only [loss, rest, ht, hc, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

/-- The geometric specialization to the effective sets of Section 4.
The domain and positions are arbitrary, so labels may have repeated positions.
No covering or exclusivity hypothesis on effective sets is needed. -/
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
  classical
  have lift (f : Fin (n + 1) → Fin L) (cover : ∀ x ∈ E, ∃ j, H (f j) j x)
      (x : Fin N) : ∃ j, x ∈ F (f j) j := by
    by_cases live : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := live
      exact ⟨i, (eff _ _ _).mpr (.inl hi)⟩
    · obtain ⟨i, hi⟩ := cover (P x) (positions x)
      exact ⟨i, (eff _ _ _).mpr (.inr ⟨hi, fun j hj => live ⟨j, hj⟩⟩)⟩
  have old (i) (x) (hx : x ∈ B i) (a j) : x ∈ F a j ↔ j = i := by
    rw [eff]
    constructor
    · rintro (hj | h)
      · by_contra hne
        exact disjoint_left.mp (disj j i hne) hj hx
      · exact (h.2 i hx).elim
    · rintro rfl
      exact .inl hx
  have gain (a j) : ((F a j \ F a₀ j).card : ℝ) ≤ s :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (diam a a₀ j)
  obtain ⟨C, hC, ext, sub, size⟩ :=
    commonSubsets E H hd affine rows extractCover F lift B old b total a₀ δ s hδ hs (upper a₀) gain
  refine ⟨C, hC, ext, sub, ?_, size⟩
  intro a i x hx
  rcases (eff a i x).mp (sub a i hx) with mem | hit
  · exact inside a i x mem
  · exact hit.1

end Vale
