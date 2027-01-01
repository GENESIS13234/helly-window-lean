import Vale.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The scale gap and the split in Section 4. Distances are raw label counts.
An ordered pair of centres can cross a monotone threshold only once.
-/

namespace Vale
open Finset

/-- The N²+1 disjoint candidate intervals outnumber the ordered pairs.
The predicate means that two centres are within the stated threshold. -/
theorem clusterGap {α : Type*} [Fintype α] {N : ℕ} (size : Fintype.card α ≤ N)
    (U : α → α → ℝ → Prop)
    (mono : ∀ a b s t, s ≤ t → U a b s → U a b t)
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ j : ℕ, j ≤ N^2 ∧ ∀ a b, U a b (A * (A^j * R)) → U a b (A^j * R) := by
  classical
  by_contra bad
  have witness (j : Fin (N^2 + 1)) :
      ∃ p : α × α, U p.1 p.2 (A * (A^j.val * R)) ∧ ¬ U p.1 p.2 (A^j.val * R) := by
    by_contra hn
    exact bad ⟨j.val, Nat.le_of_lt_succ j.isLt, fun a b hu =>
      Classical.byContradiction fun nu => hn ⟨(a,b), hu, nu⟩⟩
  let p (j : Fin (N^2 + 1)) := (witness j).choose
  have few : Fintype.card (α × α) < Fintype.card (Fin (N^2 + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_two]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul size size)
  have unique (j k : Fin (N^2 + 1)) (lt : j < k) (eq : p j = p k) : False := by
    have le : A * (A^j.val * R) ≤ A^k.val * R := by
      rw [← mul_assoc, mul_comm A _, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (show j.val + 1 ≤ k.val from lt)) hR
    have hj : U (p j).1 (p j).2 (A * (A^j.val * R)) := (witness j).choose_spec.1
    rw [eq] at hj
    exact (witness k).choose_spec.2 (mono _ _ _ _ le hj)
  obtain ⟨j, k, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt p few
  exact (lt_or_gt_of_ne ne).elim (fun h => unique j k h eq) (fun h => unique k j h eq.symm)

private def labelDist {P : ℕ} (S T : Finset (Fin P)) : ℝ :=
  ((S \ T).card : ℝ) + ((T \ S).card : ℝ)

private theorem labelTriangle {P : ℕ} (S T U : Finset (Fin P)) :
    labelDist S U ≤ labelDist S T + labelDist T U := by
  have bound (X Y Z : Finset (Fin P)) :
      ((X \ Z).card : ℝ) ≤ ((X \ Y).card : ℝ) + ((Y \ Z).card : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hX, hZ⟩ := mem_sdiff.mp hx
    by_cases hY : x ∈ Y
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hY, hZ⟩))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hX, hY⟩))
  unfold labelDist
  linarith only [bound S T U, bound U T S]

private theorem labelSymm {P : ℕ} (S T : Finset (Fin P)) :
    labelDist S T = labelDist T S := add_comm _ _

/-- Group an arbitrary finite family with an N-centre net of radius R.
The same scale works at every coordinate and for every pair of rows.
Equal keys have diameter at most 3s. Different keys have a coordinate
with distance strictly greater than (A−2)s. -/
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
  classical
  let d (a b : Fin M) (i : Fin h) := labelDist (F a i) (F b i)
  have sym (a b : Fin M) (i) : d a b i = d b a i := labelSymm _ _
  have tri (a b c : Fin M) (i) : d a c i ≤ d a b i + d b c i := labelTriangle _ _ _
  let U (a b : ↥C) (s : ℝ) := ∀ i, d a.val b.val i ≤ s
  have one : 1 ≤ A := by linarith only [hA]
  have card : Fintype.card ↥C ≤ N := by simpa only [Fintype.card_coe] using size
  obtain ⟨j, small, gap⟩ := clusterGap card U
    (fun _ _ _ _ le hu i => (hu i).trans le) A R one hR
  let s := A^j * R
  have rs : R ≤ s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) one) hR
  have hs : 0 ≤ s := hR.trans rs
  have flip (a b : ↥C) (hab : U a b s) : U b a s :=
    fun i => (sym b.val a.val i).le.trans (hab i)
  have chain (a b c : ↥C) (hab : U a b s) (hbc : U b c s) : U a c s := by
    apply gap
    intro i
    apply (tri a.val b.val c.val i).trans
    exact (add_le_add (hab i) (hbc i)).trans
      (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hA.le hs)
  let cls (a : ↥C) := univ.filter (fun b => U a b s)
  have live (a : ↥C) : (cls a).Nonempty := by
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro i
    simpa [d, labelDist] using hs
  let rep (a : ↥C) := (cls a).min' (live a)
  have tagged (a : ↥C) : U a (rep a) s := (mem_filter.mp (min'_mem _ (live a))).2
  have ident (a b : ↥C) : rep a = rep b ↔ U a b s := by
    constructor
    · intro eq
      have ha := tagged a
      rw [eq] at ha
      exact chain _ _ _ ha (flip _ _ (tagged b))
    · intro close
      have eq : cls a = cls b := by
        ext x
        simp only [cls, mem_filter, mem_univ, true_and]
        exact ⟨fun h => chain _ _ _ (flip _ _ close) h, fun h => chain _ _ _ close h⟩
      exact (show (cls a).min' (live a) = (cls b).min' (live b) by
        apply le_antisymm
        · exact min'_le _ _ (eq.symm ▸ min'_mem _ (live b))
        · exact min'_le _ _ (eq ▸ min'_mem _ (live a)))
  let c (a : Fin M) : ↥C := ⟨(net a).choose, (net a).choose_spec.1⟩
  have near (a : Fin M) (i) : d a (c a).val i ≤ s := ((net a).choose_spec.2 i).trans rs
  have back (a : Fin M) (i) : d (c a).val a i ≤ s := (sym _ _ i).le.trans (near a i)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥C ≤ Fintype.card (Fin N) by rw [Fintype.card_fin]; exact card)
  refine ⟨j, fun a => emb (rep (c a)), small, ?_, ?_⟩
  · intro a b eq i
    have close := (ident _ _).mp (emb.injective eq) i
    change d a b i ≤ 3 * s
    linarith only [tri a (c a).val b i, tri (c a).val (c b).val b i,
      near a i, back b i, close]
  · intro a b ne
    by_contra! weak
    apply ne
    apply congrArg emb
    apply (ident _ _).mpr
    apply gap
    intro i
    have bound : d a b i ≤ (A - 2) * s := weak i
    change d (c a).val (c b).val i ≤ A * s
    linarith only [tri (c a).val a (c b).val i, tri a b (c b).val i,
      back a i, near b i, bound]

/-- The core of a descendant is inside the effective set computed at its
ancestor, for any tuple still retained. Only pointwise nesting, disjointness
and containment in the actual cap are required. -/
theorem descendantInside {h P : ℕ} (B C F : Fin h → Finset (Fin P)) (H : Fin h → Fin P → Prop)
    (effective : ∀ i x, x ∈ F i ↔ x ∈ B i ∨ (H i x ∧ ∀ j, x ∉ B j))
    (grow : ∀ i, B i ⊆ C i) (apart : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (inside : ∀ i, ∀ x ∈ C i, H i x) :
    ∀ i, C i ⊆ F i := by
  intro i x hx
  rw [effective]
  by_cases mem : x ∈ B i
  · exact .inl mem
  · refine .inr ⟨inside i x hx, ?_⟩
    intro j hj
    by_cases eq : i = j
    · exact mem (eq.symm ▸ hj)
    · exact disjoint_left.mp (apart i j eq) hx (grow j hj)

private theorem clusterDistance {P : ℕ} (X C F : Finset (Fin P))
    (b δ w : ℝ) (sub : X ⊆ C) (inc : C ⊆ F)
    (lo : b - w ≤ (X.card : ℝ)) (hi : (F.card : ℝ) ≤ b + δ) :
    labelDist F C ≤ δ + w := by
  have size : ((F \ C).card : ℝ) + (C.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card inc
  have mono : (X.card : ℝ) ≤ (C.card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
  unfold labelDist
  rw [sdiff_eq_empty_iff_subset.mpr inc, card_empty, Nat.cast_zero, add_zero]
  linarith only [size, lo, hi, mono]

/-- Permanent separation at the first common split. F and G are parent
effective sets of the representatives at the two descendants. X and Y
are the immediate child cores, C and C' are their descendants. -/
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
  obtain ⟨i, far⟩ := sep
  have left := clusterDistance _ _ _ _ _ _ (nestLeft i) (subLeft i) (loLeft i) (hiLeft i)
  have right := clusterDistance _ _ _ _ _ _ (nestRight i) (subRight i) (loRight i) (hiRight i)
  rw [labelSymm] at right
  have budget := mul_le_mul_of_nonneg_left (max_le wleft wright) hk
  have hsep := mul_lt_mul_of_pos_right ha hs
  change (A - 2) * s < labelDist (F i) (G i) at far
  refine ⟨i, ?_⟩
  change K * max w₁ w₂ < labelDist (C i) (C' i)
  linarith only [labelTriangle (F i) (C i) (G i), labelTriangle (C i) (C' i) (G i),
    left, right, budget, hsep, far, hd]

/-- The split scale is in the promised interval. Here R = 4hδ and Qδ = w.
The lower inequality is expressed without division by Q. -/
theorem splitRatio (h D A Q δ w : ℝ) (N j : ℕ)
    (hh : 1 ≤ h) (hD : 0 < D) (hA : 1 ≤ A)
    (hQ : 8 * h * D * A^(N^2) < Q) (hδ : 0 < δ) (hw : Q * δ = w) (small : j ≤ N^2) :
    let s := A^j * (4*h*δ)
    δ ≤ s ∧ 4*h*D*w ≤ Q * (D*s) ∧ D*s < w / 2 := by
  let R := 4*h*δ
  have hr : δ ≤ R := by
    have h4 : 1 ≤ 4*h := by linarith only [hh]
    simpa only [R, one_mul] using mul_le_mul_of_nonneg_right h4 hδ.le
  have pos : 0 ≤ R := hδ.le.trans hr
  have low : R ≤ A^j * R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) hA) pos
  have high := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA small) pos
  have hq : 0 < Q := lt_trans
    (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hh])) hD)
      (pow_pos (by linarith only [hA]) _)) hQ
  refine ⟨hr.trans low, ?_, ?_⟩
  · have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low hD.le) hq.le
    rw [← hw]
    exact le_trans (by unfold R; exact le_of_eq (by ring)) bound
  · have bound := mul_le_mul_of_nonneg_left high hD.le
    have le := mul_lt_mul_of_pos_right hQ hδ
    unfold R at bound
    linarith only [bound, le, hw]

/-- Combine the product net with the gap argument in one statement.
The input is precisely the exclusion of a separated coordinate family.
The net radius is twice the coordinate packing radius. -/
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
  obtain ⟨C, size, net⟩ := productNet F R hR avoid
  exact clusterNet F A (2*R) hA (by linarith only [hR]) C size net

end Vale
