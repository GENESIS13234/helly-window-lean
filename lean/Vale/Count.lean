import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
The counting step of Lemma 5(b).  The source consists of the sets of
`n + 1` rows.  A record contains a set of `n` rows and one choice in that
set for each of the `n` remaining slots.  Repetitions are allowed.
-/

namespace Vale

/-- There are strictly more row sets than records when the number of rows
exceeds the budget for records. -/
theorem moreRowsOfLt (n L : ℕ) (h : (n + 1) * n ^ n + n < L) :
    Nat.card {S : Finset (Fin L) // S.card = n + 1} >
      Nat.card (Σ T : {T : Finset (Fin L) // T.card = n}, Fin n → ↥(T.val)) := by
  have fiber (T : {T : Finset (Fin L) // T.card = n}) :
      Nat.card (Fin n → ↥(T.val)) = n ^ n := by
    rw [Nat.card_fun, Nat.card_eq_finsetCard, T.property, Nat.card_fin]
  rw [Nat.card_sigma]
  simp only [fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  have bound : L.choose n * n ^ n * (n + 1) < L.choose (n + 1) * (n + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (n ^ n), Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  exact Nat.lt_of_mul_lt_mul_right bound

/-- The row count in the manuscript, including the case `n = 0`. -/
theorem moreRows (n : ℕ) :
    Nat.card {S : Finset (Fin ((n + 1) * n ^ n + (n + 1))) // S.card = n + 1} >
      Nat.card (Σ T : {T : Finset (Fin ((n + 1) * n ^ n + (n + 1))) // T.card = n},
        Fin n → ↥(T.val)) :=
  moreRowsOfLt n _ (by omega)

/-- The pigeonhole step in Lemma 5(b).  A chosen transversal for each
row set takes its value at `i` only once.  Two choices agree off `i` and
have distinct values at `i`. -/
theorem pigeonSwitch {n L : ℕ}
    (f : {S : Finset (Fin L) // S.card = n + 1} → Fin (n + 1) → Fin L)
    (i : Fin (n + 1)) (hsel : ∀ S j, f S j ∈ S.val)
    (hsep : ∀ S j, j ≠ i → f S j ≠ f S i) (h : (n + 1) * n ^ n + n < L) :
    ∃ S T, f S i ≠ f T i ∧ ∀ j, j ≠ i → f S j = f T j := by
  let Rows := {S : Finset (Fin L) // S.card = n + 1}
  let Key := Σ T : {T : Finset (Fin L) // T.card = n}, Fin n → ↥(T.val)
  have size (S : Rows) : (S.val.erase (f S i)).card = n := by
    rw [Finset.card_erase_of_mem (hsel S i), S.property, Nat.add_sub_cancel]
  let key : Rows → Key := fun S =>
    ⟨⟨S.val.erase (f S i), size S⟩, fun k =>
      ⟨f S (i.succAbove k), Finset.mem_erase.mpr
        ⟨hsep S _ (Fin.succAbove_ne i k), hsel S _⟩⟩⟩
  have lt : Fintype.card Key < Fintype.card Rows := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact moreRowsOfLt n L h
  obtain ⟨S, T, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key lt
  refine ⟨S, T, ?_, ?_⟩
  · intro same
    have erased : S.val.erase (f S i) = T.val.erase (f T i) :=
      congrArg (fun k : Key => k.1.val) eq
    apply ne
    apply Subtype.ext
    calc
      S.val = insert (f S i) (S.val.erase (f S i)) := (Finset.insert_erase (hsel S i)).symm
      _ = insert (f T i) (T.val.erase (f T i)) := by rw [erased, same]
      _ = T.val := Finset.insert_erase (hsel T i)
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrArg (fun r : Key => (r.2 k).val) eq

end Vale
