import PartialFull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Vale.CompanionSmall
open Finset
noncomputable section
open scoped Classical

/-- Exact hereditary signed sum control: arbitrary subset of labelled positions. -/
theorem full_on_subset {d n : ℕ} {K : ℝ} (hd : 2 ≤ d) (hK : 0 ≤ K)
    (oracle : FullColorOracle d K)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d))) (Z : Finset (Fin n)) :
    ∃ w : Fin n → ℝ,
      (∀ j ∈ Z, w j = -1 ∨ w j = 1) ∧
      (∀ j ∉ Z, w j = 0) ∧
      ∀ g b, |∑ j∈Trace P g b,w j| ≤ K*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
  classical
  let e : Fin Z.card ≃ ↥Z := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨v,hv,hdis⟩ := oracle Z.card (fun j=>P (e j).val)
  let w (j : Fin n) := if hj : j∈Z then v (e.symm ⟨j,hj⟩) else 0
  refine ⟨w,fun j hj=>by simpa [w,hj] using hv (e.symm ⟨j,hj⟩),fun j hj=>by simp [w,hj],?_⟩
  intro g b
  change |∑ j∈Trace P g b, (if hj : j∈Z then v (e.symm ⟨j,hj⟩) else 0)| ≤ _
  rw [sum_on_label_subset]
  exact (hdis g b).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show Z.card ≤ n by simpa using Z.card_le_univ)) (alpha_positive d hd).le) hK)

/-- Rounds arbitrary dyadic weights without replacing actual halfspace traces.
At denominator 2^s, the error in numerator units is at most (2^s−1)K n^alpha. -/
theorem dyadic_round {d n : ℕ} {K : ℝ} (hd : 2≤d) (hK : 0≤K)
    (oracle : FullColorOracle d K)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (s : ℕ) (a : Fin n → ℕ) (ha : ∀ j,a j≤2^s) :
    ∃ b : Fin n → ℕ, (∀ j,b j≤1) ∧
      ∀ g c, |(2:ℝ)^s*(∑ j∈Trace P g c,(b j:ℝ)) - ∑ j∈Trace P g c,(a j:ℝ)|
        ≤ ((2:ℝ)^s-1)*K*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
  classical
  induction s generalizing a with
  | zero =>
    refine ⟨a,(fun j => by simpa using ha j),?_⟩
    intro g c
    simp
  | succ s ih =>
    let Z := univ.filter (fun j=>a j % 2 = 1)
    obtain ⟨w,hw,hz,hdis⟩ := full_on_subset hd hK oracle P Z
    let a' (j:Fin n) : ℕ := a j / 2 + if w j=1 then 1 else 0
    have facts (j:Fin n) : a' j≤2^s ∧ 2*(a' j:ℝ)-(a j:ℝ)=w j := by
      have h := ha j
      rw [pow_succ] at h
      by_cases hj : j∈Z
      · have odd : a j%2=1 := (mem_filter.mp hj).2
        rcases hw j hj with neg|pos
        · have eh : a' j = a j/2 := by norm_num [a',neg]
          have eq : 2*a' j+1=a j := by omega
          refine ⟨by omega, ?_⟩
          have h' : 2*(a' j:ℝ)+1=(a j:ℝ) := by exact_mod_cast eq
          linarith
        · have eh : a' j = a j/2+1:=by simp [a',pos]
          have eq : 2*a' j=a j+1 := by omega
          refine ⟨by omega,?_⟩
          have h' : 2*(a' j:ℝ)=(a j:ℝ)+1 := by exact_mod_cast eq
          linarith
      · have even : a j%2=0 := by
          have hn : a j%2 ≠ 1 := fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩)
          omega
        have eqw := hz j hj
        have eh : a' j=a j/2 := by simp [a',eqw]
        have eq : 2*a' j=a j := by omega
        refine ⟨by omega,?_⟩
        have h' : 2*(a' j:ℝ)=(a j:ℝ) := by exact_mod_cast eq
        linarith
    obtain ⟨b,hb,hbdis⟩ := ih a' (fun j=>(facts j).1)
    refine ⟨b,hb,?_⟩
    intro g c
    let T := Trace P g c
    let A := ∑ j∈T,(a j:ℝ)
    let B := ∑ j∈T,(b j:ℝ)
    let C := ∑ j∈T,(a' j:ℝ)
    let W := ∑ j∈T,w j
    let E := K*Real.rpow (n:ℝ) (Vale.Companion.alpha d)
    have eq : 2*C-A=W := by
      dsimp [C,A,W]
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl (fun j _=>(facts j).2)
    have ab : |(2:ℝ)^s*B-C| ≤ ((2:ℝ)^s-1)*E := by
      simpa only [B,C,E,mul_assoc] using hbdis g c
    have wb : |W|≤E := hdis g c
    change |(2:ℝ)^(s+1)*B-A|≤((2:ℝ)^(s+1)-1)*K*_
    have algebra : (2:ℝ)^(s+1)*B-A=2*((2:ℝ)^s*B-C)+W := by
      rw [pow_succ,←eq]
      ring
    rw [algebra]
    calc
      _ ≤ |2*((2:ℝ)^s*B-C)|+|W| := abs_add_le _ _
      _ ≤ 2*(((2:ℝ)^s-1)*E)+E := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        exact add_le_add (mul_le_mul_of_nonneg_left ab (by norm_num)) wb
      _ = _ := by rw [pow_succ]; dsimp [E]; ring

end
end Vale.CompanionSmall
