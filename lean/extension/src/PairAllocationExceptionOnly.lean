import PairAllocationGoodProduct
import PairAllocationMarkov
import PairSimultaneousUnion
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 200000
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

theorem allocation_exception_exponential {n r:ℕ} {m c:ℝ}
    (hr:2≤r) (hc:0<c) (hm:20/c≤m) (hmr:m*r=n) :
    (2:ℝ≥0∞)^(r/2+1)*(ENNReal.ofReal (Real.exp (-c*m)))^(r/10+1)≤
      ENNReal.ofReal (Real.exp (-c*n/20)) := by
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 (r/2+1)
  rw [← Real.exp_nat_mul] at hpow
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp ((r/2+1:ℕ):ℝ)*Real.exp (((r/10+1:ℕ):ℝ)*(-c*m)) := by
      simpa using mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (((r/2+1:ℕ):ℝ)+((r/10+1:ℕ):ℝ)*(-c*m)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hR : ((r/2+1:ℕ):ℝ)≤r := by exact_mod_cast (show r/2+1≤r by omega)
      have hK : (r:ℝ)/10≤((r/10+1:ℕ):ℝ) := by
        have h : r≤10*(r/10+1) := by omega
        have hh : (r:ℝ)≤10*((r/10+1:ℕ):ℝ) := by exact_mod_cast h
        linarith
      have hcm : 20≤c*m := by
        have h := (div_le_iff₀ hc).mp hm
        linarith
      have hcmn:0≤c*m:=by linarith
      have h1 := mul_le_mul_of_nonneg_left hK hcmn
      have h2 := mul_le_mul_of_nonneg_right hcm (by positivity : (0:ℝ)≤r)
      nlinarith only [h1,h2,hR,congrArg (fun x:ℝ=>c*x) hmr]

noncomputable def badMass {n r d t:ℕ} (P:Fin n→Vale.Companion.Point d) (s c:ℝ) : ℝ :=
  ∑ a:Fin n→Fin (r/2+1), allocationWeight pairGroup a*
    (if P∈badAllocationEvent (t:=t) a s c then 1 else 0)


end
end Vale.CompanionSmall
