import SymbolWeight
namespace Vale.CompanionSmall
open Finset
noncomputable section

theorem avg_const_code {n:ℕ} (c:ℝ) : fairAvg (fun _ : Fin n→Bool=>c)=c := by
  simp [fairAvg,Fintype.card_fun,nsmul_eq_mul]

theorem avg_sign_abs {n:ℕ} (a:Fin n→ℝ) (σ:ℝ) (hσ:0<σ)
    (hv: ∑ i,(a i)^2 ≤σ^2) :
    fairAvg (fun w=>|signedSum a w|)≤σ := by
  have h (w:Fin n→Bool) :
      2*σ*|signedSum a w| ≤ (signedSum a w)^2 + σ^2 := by
    nlinarith [sq_nonneg (|signedSum a w|-σ),sq_abs (signedSum a w)]
  have H := avg_mono_code h
  rw [avg_mul_code,avg_add_code,fair_sign_second_moment,avg_const_code] at H
  have hs : 2*σ*(fairAvg (fun w=>|signedSum a w|))≤2*σ^2 := by linarith
  nlinarith

/-- Coarse rounding expected absolute integer magnitude. -/
theorem avg_rounded_coarse {n:ℕ} (a:Fin n→ℝ) (σ Δ:ℝ) (hσ:0<σ) (hΔ:0<Δ)
    (hv:∑ i,(a i)^2≤σ^2) :
    fairAvg (fun w=>(nearestSymbol Δ (signedSum a w)).natAbs) ≤ σ/Δ+1 := by
  have h (w:Fin n→Bool) : ((nearestSymbol Δ (signedSum a w)).natAbs:ℝ)≤
      |signedSum a w|/Δ+1 := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact nearest_symbol_abs Δ _ hΔ
  have H := avg_mono_code h
  rw [avg_add_code,avg_const_code] at H
  simp_rw [div_eq_mul_inv,mul_comm _ Δ⁻¹] at H
  rw [avg_mul_code] at H
  have hs := mul_le_mul_of_nonneg_left (avg_sign_abs a σ hσ hv) (inv_nonneg.mpr hΔ.le)
  rw [mul_comm Δ⁻¹ σ,←div_eq_mul_inv] at hs
  linarith

/-- Tail of rounded integer magnitude, with fine widths Δ≥2σ.
This is an actual expectation, no presumed entropy estimate. -/
theorem avg_rounded_fine {n:ℕ} (a:Fin n→ℝ) (σ Δ:ℝ) (hσ:0<σ) (hΔ:0<Δ)
    (hv:∑ i,(a i)^2≤σ^2) (hf:4*σ^2≤Δ^2) :
    fairAvg (fun w=>(nearestSymbol Δ (signedSum a w)).natAbs) ≤
      8*Real.exp (-(Δ^2/(32*σ^2))) := by
  let lam := Δ/(4*σ^2)
  have hl : 0<lam := by dsimp [lam]; positivity
  have hlD : 1≤lam*Δ := by
    dsimp [lam]
    rw [div_mul_eq_mul_div,←pow_two]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hf)
  have point (w:Fin n→Bool) :
      ((nearestSymbol Δ (signedSum a w)).natAbs:ℝ) ≤
        (4*Real.exp (-lam*Δ/4))*Real.exp (lam*|signedSum a w|) := by
    let x := signedSum a w
    let k := nearestSymbol Δ x
    change (k.natAbs:ℝ)≤_
    by_cases hk:k=0
    · rw [hk]
      simp only [Int.natAbs_zero,Nat.cast_zero]
      positivity
    · have hkpos : (1:ℝ)≤k.natAbs := by exact_mod_cast (show 1≤k.natAbs by omega)
      have he := nearest_symbol_error Δ x hΔ
      have htr := abs_sub_le ((k:ℝ)*Δ) x 0
      rw [sub_zero,sub_zero,abs_sub_comm ((k:ℝ)*Δ) x,abs_mul,abs_of_pos hΔ] at htr
      change |x-(k:ℝ)*Δ|≤Δ/2 at he
      have hkabs : |(k:ℝ)|=(k.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
      rw [hkabs] at htr
      have hx : Δ/2≤|x| := by nlinarith [mul_le_mul_of_nonneg_right hkpos hΔ.le]
      have hm : (k.natAbs:ℝ)*Δ≤2*|x| := by linarith
      have he1 : (k.natAbs:ℝ)≤4*(lam*|x|/2) := by
        have h1 := mul_le_mul_of_nonneg_right hm hl.le
        have h2 := mul_le_mul_of_nonneg_left hlD (Nat.cast_nonneg k.natAbs)
        nlinarith
      have he2 : 4*(lam*|x|/2)≤4*Real.exp (lam*|x|/2) := by
        linarith [Real.add_one_le_exp (lam*|x|/2)]
      have he3 : 4*Real.exp (lam*|x|/2) ≤ 4*Real.exp (lam*|x|-lam*Δ/4) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hx hl.le
        linarith
      calc
        _ ≤ _ := he1.trans (he2.trans he3)
        _ = _ := by
          rw [show lam*|x|-lam*Δ/4=(-lam*Δ/4)+(lam*|x|) by ring,Real.exp_add]
          ring
  have H := avg_mono_code point
  rw [avg_mul_code] at H
  have M := fair_sign_abs_mgf_bound a lam hl.le
  have M' : fairAvg (fun w=>Real.exp (lam*|signedSum a w|))≤
      2*Real.exp (lam^2*σ^2/2) := by
    apply M.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by norm_num))
  calc
    _ ≤ (4*Real.exp (-lam*Δ/4))*(2*Real.exp (lam^2*σ^2/2)) :=
      H.trans (mul_le_mul_of_nonneg_left M' (by positivity))
    _ = 8*Real.exp (-lam*Δ/4+lam^2*σ^2/2) := by rw [Real.exp_add]; ring
    _ = _ := by
      congr 1
      congr 1
      dsimp [lam]
      field_simp
      ring

/-- Cost at coarse scales: only a first absolute moment is needed. -/
theorem coarse_expected_cost {n:ℕ} (a:Fin n→ℝ) (σ Δ:ℝ)
    (hσ:0<σ) (hΔ:0<Δ) (hv:∑ i,(a i)^2≤σ^2) :
    fairAvg (fun w=>coarseCost (nearestSymbol Δ (signedSum a w)))≤
      Real.log 4*(σ/Δ+2) := by
  unfold coarseCost
  push_cast
  simp_rw [add_mul,mul_comm _ (Real.log 4)]
  rw [avg_add_code,avg_mul_code,avg_const_code]
  have H := mul_le_mul_of_nonneg_left (avg_rounded_coarse a σ Δ hσ hΔ hv)
      (Real.log_nonneg (by norm_num : (1:ℝ)≤4))
  nlinarith

/-- Fine code cost decays exponentially in Δ²/σ². -/
theorem fine_expected_cost {n:ℕ} (a:Fin n→ℝ) (σ Δ ε:ℝ)
    (hσ:0<σ) (hΔ:0<Δ) (hv:∑ i,(a i)^2≤σ^2) (hf:4*σ^2≤Δ^2)
    (hε:0<ε) (hε2:ε≤1/2) :
    fairAvg (fun w=>fineCost ε (nearestSymbol Δ (signedSum a w)))≤
      2*ε+(-Real.log ε+2*Real.log 4)*(8*Real.exp (-(Δ^2/(32*σ^2)))) := by
  have H := avg_mono_code (fun w=>fine_cost_le hε hε2 (nearestSymbol Δ (signedSum a w)))
  rw [avg_add_code,avg_const_code,avg_mul_code] at H
  have hcoef : 0≤-Real.log ε+2*Real.log 4 := add_nonneg
    (neg_nonneg.mpr (Real.log_nonpos hε.le (by linarith)))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (avg_rounded_fine a σ Δ hσ hΔ hv hf) hcoef) _)

end
end Vale.CompanionSmall
