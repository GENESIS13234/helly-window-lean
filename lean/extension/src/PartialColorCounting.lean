import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Vale.CompanionSmall
open Finset
noncomputable section

def signDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (univ.filter (fun i=>u i≠v i)).card

/-- Exact finite generating sum for Hamming balls in the Boolean cube. -/
theorem hamming_generating_sum {n : ℕ} (v : Fin n → Bool) :
    ∑ u : Fin n → Bool, (1/2:ℝ) ^ signDist u v = (3/2:ℝ)^n := by
  classical
  have H (u : Fin n → Bool) : (1/2:ℝ)^signDist u v =
      ∏ i, (if u i=v i then (1:ℝ) else 1/2) := by
    unfold signDist
    have he (i:Fin n) : (if u i=v i then (1:ℝ) else 1/2) = (if u i≠v i then 1/2 else 1) := by
      by_cases h : u i=v i <;> simp [h]
    simp_rw [he]
    rw [←Finset.prod_filter]
    simp only [prod_const]
  simp_rw [H]
  let f (i : Fin n) (b : Bool) : ℝ := if b=v i then 1 else 1/2
  change (∑ u:Fin n→Bool, ∏ i, f i (u i)) = _
  rw [←Fintype.prod_sum f]
  have eq (i:Fin n) : (∑ b : Bool, if b=v i then (1:ℝ) else 1/2) = 3/2 := by
    cases h : v i <;> simp [h] <;> norm_num
  calc
    (∏ i, ∑ b:Bool, f i b) = ∏ _ : Fin n, (3/2:ℝ) := by
      apply prod_congr rfl
      intro i _
      exact eq i
    _ = _ := by simp [div_pow]

/-- Elementary upper bound for a Hamming ball of radius floor(n/4). -/
theorem hamming_ball_card {n : ℕ} (v : Fin n → Bool) :
    (((univ : Finset (Fin n→Bool)).filter (fun u=>signDist u v≤n/4)).card:ℝ)
      ≤ (9/5:ℝ)^n := by
  classical
  let B : Finset (Fin n→Bool) := univ.filter (fun u=>signDist u v≤n/4)
  have hsum : (B.card:ℝ)*(1/2:ℝ)^(n/4) ≤ (3/2:ℝ)^n := by
    calc
      _ = ∑ u∈B,(1/2:ℝ)^(n/4) := by simp
      _ ≤ ∑ u∈B,(1/2:ℝ)^signDist u v := by
        apply sum_le_sum
        intro u hu
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hu).2
      _ ≤ ∑ u:Fin n→Bool,(1/2:ℝ)^signDist u v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)
      _ = _ := hamming_generating_sum v
  have hb : (B.card:ℝ) ≤ (3/2:ℝ)^n * 2^(n/4) := by
    have hh := (le_div_iff₀ (by positivity : 0<(1/2:ℝ)^(n/4))).mpr hsum
    simpa [div_eq_mul_inv,one_div,inv_pow] using hh
  have hpow : (2:ℝ)^(n/4) ≤ (6/5:ℝ)^n := by
    calc
      _ ≤ ((6/5:ℝ)^4)^(n/4) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (6/5:ℝ)^(4*(n/4)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (B.card:ℝ) ≤ (3/2:ℝ)^n * 2^(n/4) := hb
    _ ≤ (3/2:ℝ)^n * (6/5:ℝ)^n := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num

/-- A large finite subset of signings contains two distant signings.
No asymptotic code or normal approximation is used. -/
theorem distant_signs_of_large_family {n : ℕ} (F : Finset (Fin n→Bool))
    (h : (9/5:ℝ)^n < (F.card:ℝ)) :
    ∃ u∈F, ∃ v∈F, n/4 < signDist u v := by
  classical
  have ne : F.Nonempty := by
    apply card_pos.mp
    have h' : (0:ℝ)<F.card := (by positivity : 0<(9/5:ℝ)^n).trans h
    exact_mod_cast h'
  obtain ⟨v,hv⟩ := ne
  by_contra! H
  have sub : F ⊆ univ.filter (fun u=>signDist u v≤n/4) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,H u hu v hv⟩
  have hn := card_le_card sub
  have hR : (F.card:ℝ)≤((univ.filter (fun u=>signDist u v≤n/4)).card:ℝ) := by exact_mod_cast hn
  exact (not_le_of_gt h) (hR.trans (hamming_ball_card v))

/-- Generic deterministic collision lemma. A finite code of few tuples
on a large subset of signs forces a distant collision. -/
theorem distant_code_collision {n : ℕ} {β : Type*} [DecidableEq β]
    (F : Finset (Fin n→Bool)) (code : (Fin n→Bool)→β)
    (h : ((F.image code).card:ℝ)*(9/5:ℝ)^n < (F.card:ℝ)) :
    ∃ u∈F, ∃ v∈F, code u=code v ∧ n/4 < signDist u v := by
  classical
  by_contra! H
  let fibre (c:β) := F.filter (fun u=>code u=c)
  have b (c:β) : ((fibre c).card:ℝ)≤(9/5:ℝ)^n := by
    by_contra! hb
    obtain ⟨u,hu,v,hv,hd⟩ := distant_signs_of_large_family (fibre c) hb
    have hu' := mem_filter.mp hu
    have hv' := mem_filter.mp hv
    exact (not_le_of_gt hd) (H u hu'.1 v hv'.1 (hu'.2.trans hv'.2.symm))
  have he : F = (F.image code).biUnion fibre := by
    ext u
    constructor
    · intro hu
      exact mem_biUnion.mpr ⟨code u,mem_image_of_mem _ hu,mem_filter.mpr ⟨hu,rfl⟩⟩
    · intro hu
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp hc).1
  have hd : (↑(F.image code):Set β).PairwiseDisjoint fibre := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro u ha hb
    exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have eq : F.card = ∑ c ∈ F.image code, (fibre c).card := by
    calc
      _ = ((F.image code).biUnion fibre).card := congrArg Finset.card he
      _ = _ := card_biUnion hd
  have eqR : (F.card:ℝ)=∑ c ∈ F.image code, ((fibre c).card:ℝ) := by exact_mod_cast eq
  have hs := sum_le_sum (s:=F.image code) (fun c _=>b c)
  rw [sum_const,nsmul_eq_mul] at hs
  linarith

/-- A positive normalized weight on code tuples gives a cardinal bound
on tuples whose negative-log cost is at most L. -/
theorem code_card_le_exp {β : Type*} [DecidableEq β] (C : Finset β) (p : β→ℝ)
    (L:ℝ) (hp : ∑ c∈C,p c≤1) (hl : ∀ c∈C, Real.exp (-L)≤p c) :
    (C.card:ℝ) ≤ Real.exp L := by
  have H := sum_le_sum (s:=C) hl
  rw [sum_const,nsmul_eq_mul] at H
  have hh : (C.card:ℝ)*Real.exp (-L)≤1 := H.trans hp
  rw [Real.exp_neg] at hh
  have hh' : (C.card:ℝ)/Real.exp L≤1 := by simpa [div_eq_mul_inv] using hh
  simpa using (div_le_iff₀ (Real.exp_pos L)).mp hh'

end
end Vale.CompanionSmall
