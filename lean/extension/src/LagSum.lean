import LevelScales
namespace Vale.CompanionSmall
open Finset
noncomputable section

theorem sum_lag_bound (L j:ℕ) (f:ℕ→ℝ) (A B:ℝ) (hA:0≤A) (hB:0≤B)
    (hf:∀ i∈range L, f i ≤ (if i ≤ j then A*(1/2:ℝ)^(j-i) else B*(1/2:ℝ)^(i-j))) :
    ∑ i∈range L,f i≤2*A+2*B := by
  classical
  let S0 := (range L).filter (fun i=>i≤j)
  let S1 := (range L).filter (fun i=>¬ i≤j)
  have inj0 : Set.InjOn (fun i:ℕ=>j-i) S0 := by
    intro a ha b hb hab
    have h1 : a≤j := (mem_filter.mp ha).2
    have h2 : b≤j := (mem_filter.mp hb).2
    change j-a=j-b at hab
    omega
  have inj1 : Set.InjOn (fun i:ℕ=>i-j) S1 := by
    intro a ha b hb hab
    have h1 : j < a := lt_of_not_ge (mem_filter.mp ha).2
    have h2 : j < b := lt_of_not_ge (mem_filter.mp hb).2
    change a-j=b-j at hab
    omega
  have sub0 : S0.image (fun i=>j-i)⊆range (j+1) := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact mem_range.mpr (by omega)
  have sub1 : S1.image (fun i=>i-j)⊆range L := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    have hh := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have e0 : ∑ i∈S0,f i≤2*A := by
    calc
      _ ≤ ∑ i∈S0,A*(1/2:ℝ)^(j-i) := by
        apply sum_le_sum
        intro i hi
        simpa only [if_pos (mem_filter.mp hi).2] using hf i (mem_filter.mp hi).1
      _ = ∑ l∈S0.image (fun i=>j-i),A*(1/2:ℝ)^l := by rw [sum_image inj0]
      _ ≤ ∑ l∈range (j+1),A*(1/2:ℝ)^l :=
        sum_le_sum_of_subset_of_nonneg sub0 (fun _ _ _=>by positivity)
      _ ≤ _ := by
        rw [←mul_sum]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (half_geometric_sum_le_two (j+1)) hA
  have e1 : ∑ i∈S1,f i≤2*B := by
    calc
      _ ≤ ∑ i∈S1,B*(1/2:ℝ)^(i-j) := by
        apply sum_le_sum
        intro i hi
        simpa only [if_neg (mem_filter.mp hi).2] using hf i (mem_filter.mp hi).1
      _ = ∑ l∈S1.image (fun i=>i-j),B*(1/2:ℝ)^l := by rw [sum_image inj1]
      _ ≤ ∑ l∈range L,B*(1/2:ℝ)^l :=
        sum_le_sum_of_subset_of_nonneg sub1 (fun _ _ _=>by positivity)
      _ ≤ _ := by
        rw [←mul_sum]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (half_geometric_sum_le_two L) hB
  have he : (∑ i∈S0,f i)+(∑ i∈S1,f i)=∑ i∈range L,f i := sum_filter_add_sum_filter_not _ _ _
  linarith

end
end Vale.CompanionSmall
