import CentralScale
namespace Vale.CompanionSmall
noncomputable section

def beta (d:ℕ) : ℝ := 1/(2*(d:ℝ))

theorem alpha_beta (d:ℕ) (hd:0<d) : Vale.Companion.alpha d+beta d=1/2 := by
  unfold Vale.Companion.alpha beta
  field_simp
  ring

theorem beta_positive (d:ℕ) (hd:0<d) : 0<beta d := by unfold beta; positivity

/-- Central scale for a freely varying positive code budget z, rather
than the deterministic-choice budget proportional to n. -/
theorem arbitrary_central_scale (d:ℕ) (hd:0<d) (z:ℝ) (hz:1≤z) :
    ∃ j:ℕ, (16:ℝ)^(d*j)≤z ∧ z^beta d≤4*(4:ℝ)^j := by
  classical
  let b:ℝ := (16:ℝ)^d
  have hb : 2≤b := by
    have h : (16:ℝ)^1≤(16:ℝ)^d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [b]
    norm_num at h
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt z
  have ex : ∃ k:ℕ,z<b^k := ⟨m,hm.trans_le ((by linarith : (m:ℝ)≤(m:ℝ)+1).trans (power_ge_nat_succ b hb m))⟩
  let k := Nat.find ex
  have hk : 0<k := by
    by_contra hk
    have hk0:k=0 := by omega
    have h := Nat.find_spec ex
    change z<b^k at h
    rw [hk0,pow_zero] at h
    linarith
  let j := k-1
  have hj : j<k := by omega
  have hlo : b^j≤z := by
    by_contra! h
    exact (not_le_of_gt hj) (Nat.find_min' ex h)
  have hhi : z<b^(j+1) := by
    have h := Nat.find_spec ex
    change z<b^k at h
    rw [show j+1=k by omega]
    exact h
  have hpow (j:ℕ) : b^j=(16:ℝ)^(d*j) := by dsimp [b]; rw [pow_mul]
  refine ⟨j,by simpa [hpow] using hlo,?_⟩
  have scale (i:ℕ) : ((16:ℝ)^(d*i))^beta d=(4:ℝ)^i := by
    have he : (16:ℝ)^(d*i)=((4:ℝ)^i)^(2*d) := by
      calc
        _ = ((4:ℝ)^2)^(d*i) := by norm_num
        _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
    rw [he]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    have h : ((2*d:ℕ):ℝ)*beta d=1 := by
      dsimp [beta]
      push_cast
      field_simp
    rw [h,Real.rpow_one]
  rw [hpow] at hhi
  have h := Real.rpow_le_rpow (by linarith : 0≤z) hhi.le (beta_positive d hd).le
  rw [scale,pow_succ,mul_comm] at h
  exact h

/-- Scaling identity for the residual population after a partial split.
The same geometric reserve handles both z'>=1 and the terminal base. -/
theorem residual_scale_identity (d:ℕ) (hd:0<d) (n k z:ℝ)
    (hn:0<n) (hk:0<k) (hz:0<z) :
    Real.sqrt k/(z*k/n)^beta d =
      (Real.sqrt n/z^beta d)*(k/n)^(Vale.Companion.alpha d) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.div_rpow (by positivity) hn.le,
    Real.mul_rpow hz.le hk.le,Real.div_rpow hk.le hn.le]
  have h1 : beta d+Vale.Companion.alpha d=1/2 := by simpa [add_comm] using alpha_beta d hd
  have he1 : k^(1/2:ℝ)=k^beta d*k^(Vale.Companion.alpha d) := by
    rw [←Real.rpow_add hk,h1]
  have he2 : n^(1/2:ℝ)=n^beta d*n^(Vale.Companion.alpha d) := by
    rw [←Real.rpow_add hn,h1]
  rw [he1,he2]
  field_simp

end
end Vale.CompanionSmall
