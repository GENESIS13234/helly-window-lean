import CompanionLarge
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace Vale.CompanionPacking
open Finset
noncomputable section
open scoped Classical

def agreement {N : ℕ} (A B : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun j => (j ∈ A ↔ j ∈ B))

def separation {N : ℕ} (A B : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun j => ¬(j ∈ A ↔ j ∈ B))

def pull {N L : ℕ} (sample : Fin L → Fin N) (A : Finset (Fin N)) :
    Finset (Fin L) := univ.filter (fun j => sample j ∈ A)

theorem agreement_add_separation {N : ℕ} (A B : Finset (Fin N)) :
    (agreement A B).card + (separation A B).card = N := by
  unfold agreement separation
  rw [card_filter_add_card_filter_not]
  simp

theorem pull_eq_iff {N L : ℕ} (sample : Fin L → Fin N) (A B : Finset (Fin N)) :
    pull sample A = pull sample B ↔ ∀ j, sample j ∈ agreement A B := by
  constructor
  · intro h j
    have eq := congrArg (fun S : Finset (Fin L) => j ∈ S) h
    simpa [pull, agreement] using eq
  · intro h
    ext j
    simpa [pull, agreement] using h j

theorem colliding_sample_card {N L : ℕ} (A B : Finset (Fin N)) :
    (univ.filter (fun sample : Fin L → Fin N => pull sample A = pull sample B)).card =
      (agreement A B).card ^ L := by
  let T := univ.filter (fun sample : Fin L → Fin N => pull sample A = pull sample B)
  let e : ↥T ≃ (Fin L → ↥(agreement A B)) :=
    { toFun := fun s j => ⟨s.val j, (pull_eq_iff s.val A B).mp (mem_filter.mp s.property).2 j⟩
      invFun := fun f => ⟨fun j => (f j).val, mem_filter.mpr
        ⟨mem_univ _, (pull_eq_iff (fun j => (f j).val) A B).mpr (fun j => (f j).property)⟩⟩
      left_inv := by intro s; apply Subtype.ext; rfl
      right_inv := by intro f; funext j; apply Subtype.ext; rfl }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e

/-- Finite first-moment separation, with replacement. -/
theorem separating_sample {N L : ℕ} (F : Finset (Finset (Fin N)))
    (q : ℝ) (hN : N > 0) (hq : 0 ≤ q)
    (sep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (agreement A B).card ≤ q * N)
    (budget : (F.card : ℝ)^2 * q^L < 1) :
    ∃ sample : Fin L → Fin N, Set.InjOn (pull sample) (↑F : Set (Finset (Fin N))) := by
  classical
  let pairs := (F ×ˢ F).filter (fun z => z.1 ≠ z.2)
  let bad (z : Finset (Fin N) × Finset (Fin N)) :=
    univ.filter (fun sample : Fin L → Fin N => pull sample z.1 = pull sample z.2)
  let U := pairs.biUnion bad
  have count (z : Finset (Fin N) × Finset (Fin N)) (hz : z ∈ pairs) :
      ((bad z).card : ℝ) ≤ (q * N)^L := by
    have hm := mem_filter.mp hz
    have hp := mem_product.mp hm.1
    rw [show bad z = _ from rfl, colliding_sample_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (sep _ hp.1 _ hp.2 hm.2) _
  have hcard : (U.card : ℝ) ≤ (F.card : ℝ)^2 * (q*N)^L := by
    calc
      _ ≤ (∑ z ∈ pairs, ((bad z).card : ℝ)) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _z ∈ pairs, (q*N)^L := sum_le_sum count
      _ = (pairs.card : ℝ) * (q*N)^L := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := card_filter_le (F ×ˢ F) (fun z : Finset (Fin N) × Finset (Fin N) => z.1 ≠ z.2)
        rw [card_product] at h
        simpa [pairs, pow_two] using (Nat.cast_le (α:=ℝ)).mpr h
  have hu : U.card < Fintype.card (Fin L → Fin N) := by
    have ht : (U.card : ℝ) < (N:ℝ)^L := by
      rw [mul_pow, ← mul_assoc] at hcard
      exact hcard.trans_lt (by simpa using mul_lt_mul_of_pos_right budget (pow_pos (by exact_mod_cast hN) L))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast ht
  obtain ⟨s,hs⟩ := exists_mem_notMem_of_card_lt_card (s:=U) (t:=univ)
    (by simpa using hu)
  refine ⟨s, ?_⟩
  intro A hA B hB heq
  by_contra hne
  apply hs.2
  exact mem_biUnion.mpr ⟨(A,B), mem_filter.mpr ⟨mem_product.mpr ⟨hA,hB⟩,hne⟩,
    mem_filter.mpr ⟨mem_univ _,heq⟩⟩

/-- Uniform polynomial trace growth includes repeated sample coordinates. -/
def PolynomialGrowth {N : ℕ} (F : Finset (Finset (Fin N))) (C : ℝ) (v : ℕ) : Prop :=
  ∀ (L : ℕ) (s : Fin L → Fin N), ((F.image (pull s)).card : ℝ) ≤ C * (L+1)^v

/-- Polynomial packing, by random-coordinate separation. The exponent is 2v,
not the sharper Haussler exponent v; the large-deviation chaining needs only
a polynomial with dimension-dependent exponent. -/
theorem polynomial_packing {N : ℕ} (F : Finset (Finset (Fin N)))
    (C δ : ℝ) (v : ℕ) (hN : 0 < N) (hv : 0 < v) (hC : 0 ≤ C)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (growth : PolynomialGrowth F C v)
    (sep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → δ * N ≤ (separation A B).card) :
    (F.card : ℝ) ≤ (C*((4*(v:ℝ)+3)/δ)^v)^2 := by
  classical
  by_cases he : F.card = 0
  · simp [he]; positivity
  let M : ℝ := F.card
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Nat.pos_of_ne_zero he
  have hM1 : 1 ≤ M := by dsimp [M]; exact_mod_cast Nat.pos_of_ne_zero he
  let T := Real.exp (Real.log M / (2*(v:ℝ)))
  have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
  have hT : 0 < T := Real.exp_pos _
  have hT1 : 1 ≤ T := Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg hM1) (by positivity))
  have htM : T^(2*v) = M := by
    dsimp [T]
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    have eq : 2*(v:ℝ) * (Real.log M / (2*(v:ℝ))) = Real.log M := by field_simp
    rw [eq, Real.exp_log hM]
  have hlog : Real.log M ≤ 2*(v:ℝ)*T := by
    have h := Real.log_le_sub_one_of_pos hT
    dsimp [T] at h
    rw [Real.log_exp] at h
    have hy := (div_le_iff₀ (show 0 < 2*(v:ℝ) by positivity)).mp h
    dsimp [T]
    nlinarith
  let L := ⌈(4*(v:ℝ)*T+1)/δ⌉₊
  have llo : 4*(v:ℝ)*T+1 ≤ (L:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have lhi : (L:ℝ) < (4*(v:ℝ)*T+1)/δ+1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hp : (1-δ)^L ≤ Real.exp (-δ*(L:ℝ)) := by
    calc
      _ ≤ (Real.exp (-δ))^L := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have budget : M^2 * (1-δ)^L < 1 := by
    calc
      _ ≤ M^2 * Real.exp (-δ*(L:ℝ)) := mul_le_mul_of_nonneg_left hp (sq_nonneg M)
      _ = Real.exp (2*Real.log M - δ*(L:ℝ)) := by
        rw [← Real.exp_log hM, ← Real.exp_nat_mul, ← Real.exp_add]
        norm_num; ring
      _ < 1 := by
        apply Real.exp_lt_one_iff.mpr
        nlinarith
  have sep' : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (agreement A B).card ≤ (1-δ)*N := by
    intro A ha B hb hab
    have hs := sep A ha B hb hab
    have he' := congrArg (fun z : ℕ => (z:ℝ)) (agreement_add_separation A B)
    push_cast at he'
    linarith
  obtain ⟨s,hs⟩ := separating_sample F (1-δ) hN (by linarith) sep' budget
  have hinj : (F.image (pull s)).card = F.card := card_image_of_injOn hs
  have hg := growth L s
  rw [hinj] at hg
  have lbound : (L:ℝ)+1 ≤ ((4*(v:ℝ)+3)/δ)*T := by
    have hi : (L:ℝ)*δ < 4*(v:ℝ)*T+1+δ := by
      have hh := (lt_div_iff₀ hd).mp (show (L:ℝ)-1 < (4*(v:ℝ)*T+1)/δ by linarith)
      nlinarith
    have eq : ((4*(v:ℝ)+3)/δ)*T*δ = (4*(v:ℝ)+3)*T := by field_simp
    apply le_of_mul_le_mul_right _ hd
    rw [eq]
    nlinarith
  have hpoly : M ≤ C * (((4*(v:ℝ)+3)/δ)*T)^v :=
    hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lbound _) hC)
  rw [mul_pow, ← mul_assoc] at hpoly
  let D := C*((4*(v:ℝ)+3)/δ)^v
  have hpow : T^v * T^v = M := by rw [← pow_add, ← two_mul, htM]
  have hz : 0 < T^v := pow_pos hT _
  have hb : T^v ≤ D := by
    apply le_of_mul_le_mul_right _ hz
    rw [hpow]
    exact hpoly
  change M ≤ D^2
  rw [← hpow, ← pow_two]
  exact pow_le_pow_left₀ hz.le hb _

theorem separation_comm {N : ℕ} (A B : Finset (Fin N)) :
    separation A B = separation B A := by
  ext j
  simp [separation, iff_comm]

theorem separation_self {N : ℕ} (A : Finset (Fin N)) : separation A A = ∅ := by
  ext j
  simp [separation]

/-- A maximal separated subfamily is an actual-trace metric net. -/
theorem maximal_separated_net {N : ℕ} (F : Finset (Finset (Fin N))) (δ : ℝ) (hd : 0 < δ) :
    ∃ P : Finset (Finset (Fin N)), P ⊆ F ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → δ*N ≤ (separation A B).card) ∧
      (∀ A ∈ F, ∃ B ∈ P, (separation A B).card ≤ δ*N) := by
  classical
  let good (P : Finset (Finset (Fin N))) : Prop :=
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → δ*N ≤ (separation A B).card
  let V := F.powerset.filter good
  have hn : V.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset F), by simp [good]⟩⟩
  obtain ⟨P,hP,maxP⟩ := exists_max_image V card hn
  have hsub := mem_powerset.mp (mem_filter.mp hP).1
  have hg := (mem_filter.mp hP).2
  refine ⟨P,hsub,hg,?_⟩
  intro A hA
  by_cases ha : A ∈ P
  · exact ⟨A,ha,by rw [separation_self]; simp; positivity⟩
  by_contra hnot
  push Not at hnot
  have hnew : good (insert A P) := by
    intro X hx Y hy hxy
    rcases mem_insert.mp hx with hxa | hxP
    · subst X
      rcases mem_insert.mp hy with hya | hyP
      · exact (hxy hya.symm).elim
      · exact (hnot Y hyP).le
    · rcases mem_insert.mp hy with hya | hyP
      · subst Y
        rw [separation_comm]
        exact (hnot X hxP).le
      · exact hg X hxP Y hyP hxy
  have hmem : insert A P ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA hsub),hnew⟩
  have h := maxP _ hmem
  rw [card_insert_of_notMem ha] at h
  omega

/-- General dimension-dependent net bound for every finite class with
polynomial trace growth, uniform in the number and positions of labels. -/
theorem polynomial_actual_trace_net {N : ℕ} (F : Finset (Finset (Fin N)))
    (C δ : ℝ) (v : ℕ) (hN : 0 < N) (hv : 0 < v) (hC : 0 ≤ C)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (growth : PolynomialGrowth F C v) :
    ∃ P : Finset (Finset (Fin N)), P ⊆ F ∧
      (P.card : ℝ) ≤ (C*((4*(v:ℝ)+3)/δ)^v)^2 ∧
      (∀ A ∈ F, ∃ B ∈ P, (separation A B).card ≤ δ*N) := by
  obtain ⟨P,hsub,hsep,hcover⟩ := maximal_separated_net F δ hd
  have hG : PolynomialGrowth P C v := by
    intro L s
    exact (Nat.cast_le.mpr (card_le_card (image_subset_image hsub))).trans (growth L s)
  exact ⟨P,hsub,polynomial_packing P C δ v hN hv hC hd hd1 hG hsep,hcover⟩

end
end Vale.CompanionPacking
