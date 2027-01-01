import ChainBudget
namespace Vale.CompanionSmall
open Finset
noncomputable section

def scaleSigma (n i:ℕ) : ℝ := Real.sqrt n/(4:ℝ)^i
def scaleWidth (n j i:ℕ) : ℝ := 2*Real.sqrt n/((4:ℝ)^j*(2:ℝ)^((j-i)+(i-j)))
def scaleEps (d j i:ℕ) : ℝ := 1/(16:ℝ)^((d+1)*(i-j))

theorem scale_sigma_pos {n:ℕ} (hn:0<n) (i:ℕ) : 0<scaleSigma n i := by
  unfold scaleSigma
  exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) (by positivity)
theorem scale_width_pos {n:ℕ} (hn:0<n) (j i:ℕ) : 0<scaleWidth n j i := by
  unfold scaleWidth
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hn))) (by positivity)

theorem scale_sigma_sq (n i:ℕ) : (scaleSigma n i)^2=(n:ℝ)/(16:ℝ)^i := by
  unfold scaleSigma
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n),←pow_mul]
  rw [mul_comm i 2,pow_mul]
  norm_num

theorem coarse_scale_ratio {n j i:ℕ} (hn:0<n) (hi : i ≤ j) :
    scaleSigma n i/scaleWidth n j i=(8:ℝ)^(j-i)/2 := by
  unfold scaleSigma scaleWidth
  rw [Nat.sub_eq_zero_of_le hi,add_zero]
  have h4 : (4:ℝ)^j=(4:ℝ)^i*4^(j-i) := by rw [←pow_add,Nat.add_sub_of_le hi]
  have h8 : (8:ℝ)^(j-i)=4^(j-i)*2^(j-i) := by rw [←mul_pow]; norm_num
  rw [h4,h8]
  have hs : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp

theorem fine_scale_ratio {n j i:ℕ} (hn:0<n) (hi : j ≤ i) :
    scaleWidth n j i/scaleSigma n i=2*(2:ℝ)^(i-j) := by
  unfold scaleSigma scaleWidth
  rw [Nat.sub_eq_zero_of_le hi,zero_add]
  have h4 : (4:ℝ)^i=(4:ℝ)^j*4^(i-j) := by rw [←pow_add,Nat.add_sub_of_le hi]
  have h4l : (4:ℝ)^(i-j)=2^(i-j)*2^(i-j) := by rw [←mul_pow]; norm_num
  rw [h4,h4l]
  have hs : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp

theorem fine_scale_square {n j i:ℕ} (hn:0<n) (hi : j < i) :
    4*(scaleSigma n i)^2 ≤ (scaleWidth n j i)^2 ∧
      (scaleWidth n j i)^2/(32*(scaleSigma n i)^2)=(4:ℝ)^(i-j)/8 := by
  have hσ := scale_sigma_pos hn i
  have hΔ := scale_width_pos hn j i
  have he := fine_scale_ratio hn hi.le
  have he' : scaleWidth n j i=2*(2:ℝ)^(i-j)*scaleSigma n i := (div_eq_iff hσ.ne').mp he
  have hp : (1:ℝ)≤(2:ℝ)^(i-j) := one_le_pow₀ (by norm_num)
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (show 2≤2*(2:ℝ)^(i-j) by linarith) hσ.le
    rw [←he'] at h
    nlinarith [sq_le_sq₀ (show 0≤2*scaleSigma n i by positivity) hΔ.le |>.mpr h]
  · rw [he']
    have h4l : (4:ℝ)^(i-j)=(2^(i-j))^2 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    rw [h4l]
    field_simp
    ring

theorem scale_eps_pos (d j i:ℕ) : 0<scaleEps d j i := by unfold scaleEps; positivity
theorem scale_eps_small (d j i:ℕ) (hi : j < i) : scaleEps d j i≤1/2 := by
  unfold scaleEps
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (16:ℝ)^1≤(16:ℝ)^((d+1)*(i-j)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_pos (by omega) (by omega))
  norm_num at h
  linarith
theorem scale_eps_log (d j i:ℕ) :
    -Real.log (scaleEps d j i) = (((d+1)*(i-j):ℕ):ℝ)*Real.log 16 := by
  unfold scaleEps
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow]

/-- The full finite sum of widths is bounded by four times the central
width.  No number of levels appears in the constant. -/
theorem scale_width_sum (n j L:ℕ) :
    ∑ i∈range L,scaleWidth n j i ≤ 8*Real.sqrt n/(4:ℝ)^j := by
  classical
  let S0 := (range L).filter (fun i=>i≤j)
  let S1 := (range L).filter (fun i=>¬i≤j)
  let f (i:ℕ) : ℝ := (1/2:ℝ)^((j-i)+(i-j))
  have h0 (i:ℕ) (hi:i∈S0) : f i=(1/2:ℝ)^(j-i) := by
    have h : i≤j := (mem_filter.mp hi).2
    simp [f,Nat.sub_eq_zero_of_le h]
  have h1 (i:ℕ) (hi:i∈S1) : f i=(1/2:ℝ)^(i-j) := by
    have h : j ≤ i := Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
    simp [f,Nat.sub_eq_zero_of_le h]
  have inj0 : Set.InjOn (fun i:ℕ=>j-i) S0 := by
    intro a ha b hb hab
    have h1 : a ≤ j := (mem_filter.mp ha).2
    have h2 : b ≤ j := (mem_filter.mp hb).2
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
  have e0 : ∑ i∈S0,f i≤2 := by
    calc
      _ = ∑ i∈S0,(1/2:ℝ)^(j-i) := sum_congr rfl h0
      _ = ∑ l∈S0.image (fun i=>j-i),(1/2:ℝ)^l := (sum_image inj0).symm
      _ ≤ ∑ l∈range (j+1),(1/2:ℝ)^l :=
        sum_le_sum_of_subset_of_nonneg sub0 (fun _ _ _=>by positivity)
      _ ≤ _ := half_geometric_sum_le_two _
  have e1 : ∑ i∈S1,f i≤2 := by
    calc
      _ = ∑ i∈S1,(1/2:ℝ)^(i-j) := sum_congr rfl h1
      _ = ∑ l∈S1.image (fun i=>i-j),(1/2:ℝ)^l := (sum_image inj1).symm
      _ ≤ ∑ l∈range L,(1/2:ℝ)^l :=
        sum_le_sum_of_subset_of_nonneg sub1 (fun _ _ _=>by positivity)
      _ ≤ _ := half_geometric_sum_le_two _
  have hsum : ∑ i∈range L,f i ≤4 := by
    have he : (∑ i∈S0,f i)+(∑ i∈S1,f i)=∑ i∈range L,f i:=sum_filter_add_sum_filter_not _ _ _
    linarith
  have he (i:ℕ) : scaleWidth n j i=(2*Real.sqrt n/(4:ℝ)^j)*f i := by
    unfold scaleWidth f
    rw [div_pow]
    field_simp
    simp
  simp_rw [he]
  rw [←mul_sum]
  have h := mul_le_mul_of_nonneg_left hsum (show 0≤2*Real.sqrt (n:ℝ)/(4:ℝ)^j by positivity)
  convert h using 1 <;> ring

end
end Vale.CompanionSmall
