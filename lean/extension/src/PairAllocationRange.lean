import PairAllocationRandomBad
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

noncomputable def goodAllocatedPairs {n r:ℕ}
    (a:Fin n→Fin (r/2+1)) (t:ℕ) (s:ℝ) : Finset (Fin (r/2)) :=
  univ.filter (fun j=>2*(t+1)≤PairM a j ∧ (PairM a j:ℝ)≤2*((t:ℝ)+s)+8*s)

/-- The selected genuine pair group count is determined by the allocation,
not by the within-group colors. Success forces ≥r/5 selected groups. -/
theorem allocated_success_many_pairs {n r t d:ℕ}
    (P:Fin n→↥(Set.univ:Set (ED d))) (a:Fin n→Fin (r/2+1))
    (w:{c:Fin n→Fin r//∀ i,pairGroup (c i)=a i}) (hr:2≤r)
    (success:¬WindowFail Set.univ t P w.val) :
    (r:ℝ)/5≤((goodAllocatedPairs a t ((n:ℝ)/r-t)).card:ℝ) := by
  have h := good_pair_group_count P w.val hr success
  dsimp only at h
  unfold goodAllocatedPairs
  simpa only [pairFiber_card_eq a _ w] using h

/-- In the small range, all selected pair populations are between m and 3m,
their deletion-excess budget is ≤10s, and they satisfy the exact random-pair
lemma's range with D₁=10 D₀, as long as m≥64D₀² and m≥m₁. -/
theorem allocated_pair_range {d n r t:ℕ} (hd:2≤d)
    (D₀ m₁:ℝ) (hD:1≤D₀)
    (a:Fin n→Fin (r/2+1))
    (hsmall:Vale.Companion.SmallRange d n r t D₀ 1 (max (64*D₀^2) (max 1 m₁))) :
    let m := Vale.Companion.mean n r
    let s := Vale.Companion.excess n r t
    0<s ∧
      ∀ j∈goodAllocatedPairs a t s,
        m≤PairM a j ∧ (PairM a j:ℝ)≤3*m ∧ m₁≤PairM a j ∧
        0<PairM a j ∧ ((PairM a j:ℝ)-2*t-2≤10*s) ∧
        (PairM a j:ℝ)^(Vale.Companion.alpha d)≤10*s ∧
        10*s≤10*D₀*Real.sqrt (PairM a j) := by
  intro m s
  obtain ⟨hn,hr,hm,hlow,hhigh⟩:=hsmall
  have hm1:1≤m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmpos:0<m := zero_lt_one.trans_le hm1
  have hs:0<s := (Real.rpow_pos_of_pos hmpos _).trans_le (by simpa using hlow)
  have hm64:64*D₀^2≤m := (le_max_left _ _).trans hm
  have hmsqrt:8*D₀≤Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hm64
    rw [Real.sqrt_mul (by norm_num : 0≤(64:ℝ)),Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith)] at h
    rw [show Real.sqrt (64:ℝ)=8 by rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq_eq_abs];norm_num] at h
    exact h
  have hs8 : 8*s≤m := by
    have h:=mul_le_mul_of_nonneg_right hmsqrt (Real.sqrt_nonneg m)
    have hsq := Real.sq_sqrt hmpos.le
    nlinarith [hhigh]
  have hmt:m=(t:ℝ)+s := by dsimp [m,s,Vale.Companion.excess];ring
  refine ⟨hs,?_⟩
  intro j hj
  obtain ⟨hjlo,hjhi⟩ := mem_filter.mp hj |>.2
  have hjlo' : 2*((t:ℝ)+1)≤PairM a j := by exact_mod_cast hjlo
  have hlo : m≤PairM a j := by linarith
  have hhi : (PairM a j:ℝ)≤3*m := by linarith
  have hn₁:m₁≤m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hMpos : (0:ℝ)<PairM a j := hmpos.trans_le hlo
  have hd':(0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have ha : 0≤Vale.Companion.alpha d := by
    unfold Vale.Companion.alpha
    apply div_nonneg _ (by positivity)
    have h:(1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
    linarith
  have ha1 : Vale.Companion.alpha d≤1 := by
    unfold Vale.Companion.alpha
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : ((PairM a j:ℝ)^(Vale.Companion.alpha d))≤10*s := by
    calc
      _ ≤ (3*m)^(Vale.Companion.alpha d) := Real.rpow_le_rpow hMpos.le hhi ha
      _ = (3:ℝ)^(Vale.Companion.alpha d)*m^(Vale.Companion.alpha d) := Real.mul_rpow (by norm_num) hmpos.le
      _ ≤ 3*m^(Vale.Companion.alpha d) := mul_le_mul_of_nonneg_right (by
         simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) ha1) (by positivity)
      _ ≤ 10*s := by change 1*m^(Vale.Companion.alpha d)≤s at hlow;linarith [hlow]
  exact ⟨hlo,hhi,hn₁.trans hlo,by exact_mod_cast hMpos,by linarith,hp,
    by nlinarith [hhigh,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) (show 0≤D₀ by linarith)]⟩
end
end Vale.CompanionSmall
