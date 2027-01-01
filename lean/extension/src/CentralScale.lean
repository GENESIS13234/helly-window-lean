import CompanionTargets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Vale.CompanionSmall
noncomputable section

lemma power_ge_nat_succ (b:ℝ) (hb:2≤b) (m:ℕ) :
    (m:ℝ)+1≤b^m := by
  induction m with
  | zero=>norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hb (show 0≤b^m by positivity)
    nlinarith [show (1:ℝ)≤b^m from one_le_pow₀ (by linarith)]

/-- Choose the central base-16 scale without any rounded real logarithm.
For n sufficiently large, the complete code cost ≤K*16^(dj) fits the
collision budget, and the central width has exactly the manuscript exponent. -/
theorem choose_central_scale (d:ℕ) (hd:2≤d) (K:ℝ) (hK:0<K) :
    ∃ H:ℝ,0<H ∧ ∃ n₀:ℕ,20≤n₀ ∧ ∀ n≥n₀,∃ j:ℕ,
      K*(16:ℝ)^(d*j)≤(n:ℝ)*Real.log (21/20)/2 ∧
      Real.sqrt n/(4:ℝ)^j≤H*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
  classical
  let ell := Real.log (21/20)
  have hell : 0<ell := Real.log_pos (by norm_num)
  let H : ℝ := 1+2*K*(16:ℝ)^d/ell
  have hH : 0<H := by dsimp [H]; positivity
  have hH1 : 1≤H := by dsimp [H]; linarith [show 0≤2*K*(16:ℝ)^d/ell by positivity]
  refine ⟨H,hH,20+⌈2*K/ell⌉₊,by omega,?_⟩
  intro n hn
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  let X : ℝ := (n:ℝ)*ell/(2*K)
  have hX : 1≤X := by
    have h : 2*K/ell≤(n:ℝ) :=
      (Nat.le_ceil (2*K/ell)).trans (Nat.cast_le.mpr (by omega))
    have hh := (div_le_iff₀ hell).mp h
    exact (one_le_div (by positivity)).mpr hh
  let b : ℝ := (16:ℝ)^d
  have hb : 2≤b := by
    have h : (16:ℝ)^1≤(16:ℝ)^d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [b]
    norm_num at h
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt X
  have ex : ∃ k:ℕ,X<b^k := ⟨m,hm.trans_le ((by linarith : (m:ℝ)≤(m:ℝ)+1).trans (power_ge_nat_succ b hb m))⟩
  let k := Nat.find ex
  have hk : 0<k := by
    by_contra hk
    have hk0:k=0 := by omega
    have h := Nat.find_spec ex
    change X<b^k at h
    rw [hk0,pow_zero] at h
    linarith
  let j := k-1
  have hj : j<k := by omega
  have hlo : b^j≤X := by
    by_contra! h
    exact (not_le_of_gt hj) (Nat.find_min' ex h)
  have hhi : X<b^(j+1) := by
    have h := Nat.find_spec ex
    change X<b^k at h
    rw [show j+1=k by omega]
    exact h
  have hpow : b^j=(16:ℝ)^(d*j) := by dsimp [b]; rw [pow_mul]
  rw [hpow] at hlo
  refine ⟨j,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0<2*K)).mp hlo
    try dsimp [X] at h
    linarith
  · have hN : (n:ℝ)≤H*(16:ℝ)^(d*j) := by
      rw [pow_succ,hpow] at hhi
      have h := (div_lt_iff₀ (by positivity : 0<2*K)).mp hhi
      dsimp [X,b] at h
      dsimp [H]
      have hh := mul_le_mul_of_nonneg_right (show 0≤(16:ℝ)^(d*j) by positivity) (show 0≤ell by linarith)
      apply (le_of_mul_le_mul_right _ hell)
      field_simp
      nlinarith
    let a : ℝ := 1/(2*(d:ℝ))
    have ap:0<a := by dsimp [a]; positivity
    have a1:a≤1 := by
      dsimp [a]
      exact (div_le_iff₀ (by positivity)).mpr (by
        have h : (2:ℝ)≤d := by exact_mod_cast hd
        linarith)
    have scale : Real.rpow ((16:ℝ)^(d*j)) a=(4:ℝ)^j := by
      have he : (16:ℝ)^(d*j)=((4:ℝ)^j)^(2*d) := by
        calc
          _ = ((4:ℝ)^2)^(d*j) := by norm_num
          _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
      rw [he]
      change (((4:ℝ)^j)^(2*d:ℕ))^a=_
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      have h : ((2*d:ℕ):ℝ)*a=1 := by
        dsimp [a]
        push_cast
        field_simp
      rw [h,Real.rpow_one]
    have ha := Real.rpow_le_rpow hnR.le hN ap.le
    rw [Real.mul_rpow hH.le (by positivity)] at ha
    change (n:ℝ)^a≤H^a*Real.rpow ((16:ℝ)^(d*j)) a at ha
    rw [scale] at ha
    have hHpow : H^a≤H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hH1 a1
    have hh : (n:ℝ)^a≤H*(4:ℝ)^j := ha.trans (mul_le_mul_of_nonneg_right hHpow (by positivity))
    have hexp : a+Vale.Companion.alpha d=1/2 := by
      dsimp [a,Vale.Companion.alpha]
      field_simp
      ring
    have hs : Real.sqrt (n:ℝ)=((n:ℝ)^a)*((n:ℝ)^(Vale.Companion.alpha d)) := by
      rw [←Real.rpow_add hnR,hexp,Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hs]
    have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hnR.le (Vale.Companion.alpha d))
    change (n:ℝ)^a*(n:ℝ)^(Vale.Companion.alpha d)≤H*(n:ℝ)^(Vale.Companion.alpha d)*(4:ℝ)^j
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hm

end
end Vale.CompanionSmall
