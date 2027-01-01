import SignCodeMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Vale.CompanionSmall
open Finset
noncomputable section

def coarseWeight (k:ℤ) : ℝ := (1/4:ℝ)^(k.natAbs+1)
def coarseCost (k:ℤ) : ℝ := (k.natAbs+1:ℕ)*Real.log 4

lemma coarse_weight_nonnegative (k:ℤ) : 0≤coarseWeight k := by
  unfold coarseWeight
  positivity

lemma coarse_cost_nonnegative (k:ℤ) : 0≤coarseCost k := by
  unfold coarseCost
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

theorem code_geometric_sum (m:ℕ) :
    ∑ k∈range m, (1/4:ℝ)^(k+1) = (1-(1/4:ℝ)^m)/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem code_geometric_finite (T:Finset ℕ) :
    ∑ k∈T, (1/4:ℝ)^(k+1) ≤ 1/3 := by
  have sub : T⊆range (T.sup id+1) := fun k hk=> mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hk))
  calc
    _ ≤ ∑ k∈range (T.sup id+1),(1/4:ℝ)^(k+1) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
    _ = _ := code_geometric_sum _
    _ ≤ _ := by linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/4) (T.sup id+1)]

/-- The coarse symbol weights are genuinely subnormalized over any
finite set of integer symbols; no implicit infinite mass is assumed. -/
theorem coarse_weight_normalized (C:Finset ℤ) : ∑ k∈C,coarseWeight k≤1 := by
  classical
  let C0 := C.filter (fun k=>0≤k)
  let C1 := C.filter (fun k=>¬0≤k)
  have inj0 : Set.InjOn Int.natAbs C0 := by
    intro a ha b hb h
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    rcases Int.natAbs_eq_natAbs_iff.mp h with he|he <;> omega
  have inj1 : Set.InjOn Int.natAbs C1 := by
    intro a ha b hb h
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    rcases Int.natAbs_eq_natAbs_iff.mp h with he|he <;> omega
  have h0 : ∑ k∈C0,coarseWeight k ≤1/3 := by
    calc
      _ = ∑ k∈C0.image Int.natAbs,(1/4:ℝ)^(k+1) := by
        rw [sum_image inj0]
        rfl
      _ ≤ _ := code_geometric_finite _
  have h1 : ∑ k∈C1,coarseWeight k ≤1/3 := by
    calc
      _ = ∑ k∈C1.image Int.natAbs,(1/4:ℝ)^(k+1) := by
        rw [sum_image inj1]
        rfl
      _ ≤ _ := code_geometric_finite _
  have he : (∑ k∈C0,coarseWeight k)+(∑ k∈C1,coarseWeight k) = ∑ k∈C,coarseWeight k := by
    exact sum_filter_add_sum_filter_not _ _ _
  linarith

theorem coarse_exp_eq_weight (k:ℤ) : Real.exp (-coarseCost k)=coarseWeight k := by
  unfold coarseCost coarseWeight
  rw [neg_mul_eq_mul_neg,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)]
  norm_num

def fineWeight (ε:ℝ) (k:ℤ) : ℝ :=
  if k=0 then 1-ε else ε*coarseWeight k

def fineCost (ε:ℝ) (k:ℤ) : ℝ :=
  if k=0 then 2*ε else -Real.log ε+coarseCost k

theorem fine_weight_nonnegative {ε:ℝ} (hε:0<ε) (hε2:ε≤1/2) (k:ℤ) :
    0≤fineWeight ε k := by
  unfold fineWeight
  split
  · linarith
  · exact mul_nonneg hε.le (coarse_weight_nonnegative _)

theorem fine_cost_nonnegative {ε:ℝ} (hε:0<ε) (hε2:ε≤1/2) (k:ℤ) :
    0≤fineCost ε k := by
  unfold fineCost
  split
  · positivity
  · exact add_nonneg (neg_nonneg.mpr (Real.log_nonpos hε.le (by linarith))) (coarse_cost_nonnegative _)

theorem fine_weight_normalized {ε:ℝ} (hε:0<ε) (hε2:ε≤1/2) (C:Finset ℤ) :
    ∑ k∈C,fineWeight ε k≤1 := by
  classical
  let C0 := C.filter (fun k=>k=0)
  let C1 := C.filter (fun k=>¬k=0)
  have h0 : ∑ k∈C0,fineWeight ε k≤1-ε := by
    have hs : C0⊆({0}:Finset ℤ) := by
      intro k hk
      exact mem_singleton.mpr (mem_filter.mp hk).2
    calc
      _ ≤ ∑ k∈({0}:Finset ℤ),fineWeight ε k :=
        sum_le_sum_of_subset_of_nonneg hs (fun k _ _=>fine_weight_nonnegative hε hε2 k)
      _ = _ := by simp [fineWeight]
  have h1 : ∑ k∈C1,fineWeight ε k≤ε := by
    calc
      _ = ∑ k∈C1,ε*coarseWeight k := by
        apply sum_congr rfl
        intro k hk
        exact if_neg (mem_filter.mp hk).2
      _ = ε*(∑ k∈C1,coarseWeight k) := by rw [mul_sum]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (coarse_weight_normalized C1) hε.le
  have he : (∑ k∈C0,fineWeight ε k)+(∑ k∈C1,fineWeight ε k)=∑ k∈C,fineWeight ε k :=
    sum_filter_add_sum_filter_not _ _ _
  linarith

theorem fine_exp_le_weight {ε:ℝ} (hε:0<ε) (hε2:ε≤1/2) (k:ℤ) :
    Real.exp (-fineCost ε k)≤fineWeight ε k := by
  unfold fineCost fineWeight
  split
  · rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      _ ≤ (1-ε)*(1+2*ε) := by nlinarith [mul_nonneg hε.le (show 0≤1-2*ε by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (2*ε)) (by linarith)
  · rw [neg_add,neg_neg,Real.exp_add,Real.exp_log hε,coarse_exp_eq_weight]

theorem fine_cost_le {ε:ℝ} (hε:0<ε) (hε2:ε≤1/2) (k:ℤ) :
    fineCost ε k ≤ 2*ε+(-Real.log ε+2*Real.log 4)*(k.natAbs:ℝ) := by
  by_cases h:k=0
  · simp [h,fineCost]
  · have h1 : (1:ℝ)≤(k.natAbs:ℝ) := by
      exact_mod_cast (show 1≤k.natAbs by omega)
    have hL := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    have hE := neg_nonneg.mpr (Real.log_nonpos hε.le (by linarith))
    have hh1 := mul_le_mul_of_nonneg_left h1 hE
    have hh2 := mul_le_mul_of_nonneg_left (show (k.natAbs:ℝ)+1≤2*k.natAbs by linarith) hL
    simp only [fineCost,if_neg h,coarseCost,Nat.cast_add,Nat.cast_one]
    nlinarith

end
end Vale.CompanionSmall
