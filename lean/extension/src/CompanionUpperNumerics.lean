import CompanionBlockParameters
import CompanionCrossover

namespace Vale.CompanionLarge

theorem grouped_failure_poly {h r k : ℕ} (hh : 0 < h) (hr : 0 < r)
    {J K : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    let Q := 2+J
    let R := (r:ℝ)*Real.exp (-J/(h:ℝ))
    ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h * (K*Q^k)^h * Real.exp (32+(h:ℝ)-J) ≤
      (Real.exp (32+(h:ℝ))*K^h*Q^(h*(k+1)))*R^h := by
  dsimp only
  let Q := 2+J
  let R := (r:ℝ)*Real.exp (-J/(h:ℝ))
  have Qn : 0 ≤ Q := by dsimp [Q]; linarith
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hr
  have base : ((1+r*(⌊J⌋₊+1):ℕ):ℝ) ≤ (r:ℝ)*Q := by
    push_cast
    dsimp [Q]
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hJ) (Nat.cast_nonneg r),r1]
  change _ ≤ Real.exp (32+(h:ℝ))*K^h*Q^(h*(k+1))*R^h
  have pR : R^h = (r:ℝ)^h*Real.exp (-J) := by
    dsimp [R]
    rw [mul_pow,← Real.exp_nat_mul]
    congr 2
    field_simp [Nat.cast_ne_zero.mpr hh.ne']
  have pQ : Q^(h*(k+1)) = Q^h*(Q^k)^h := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h k,pow_add,pow_mul]
    ring
  calc
    _ ≤ ((r:ℝ)*Q)^h*(K*Q^k)^h*Real.exp (32+(h:ℝ)-J) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) base _) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,Real.exp_sub,pR,pQ,Real.exp_neg]; ring

/-- Sizing inequalities for the local tree with A=A₀√m, used when the
mean may grow arbitrarily faster than the binomial rate. -/
theorem tree_rate_sizing {J m A₀ B etaR : ℝ}
    (hJ : 2 ≤ J) (Jm : J ≤ 2*m) (hA : 0 ≤ A₀)
    (large : 160*A₀ ≤ J) (hB : J^4 ≤ B)
    (he : 0 ≤ etaR) (etaSize : etaR*Real.sqrt m ≤ 8*Real.sqrt J) :
    40*(A₀*Real.sqrt m) ≤ m*Real.sqrt B ∧
    20*(A₀*Real.sqrt m)*etaR ≤ Real.sqrt B := by
  have m1 : 1 ≤ m := by linarith
  have Jn : 0 ≤ J := by linarith
  have J1 : 1 ≤ J := by linarith
  have ms : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt m1
  have Bs : J^2 ≤ Real.sqrt B := by
    have H := Real.sqrt_le_sqrt hB
    rw [show J^4=(J^2)^2 by ring,Real.sqrt_sq (sq_nonneg J)] at H
    exact H
  have J2 : J ≤ J^2 := by nlinarith
  have Js : Real.sqrt J ≤ J := (Real.sqrt_le_sqrt J2).trans_eq (Real.sqrt_sq Jn)
  have hA40 : 40*A₀ ≤ Real.sqrt m*Real.sqrt B := by
    calc
      _ ≤ J := by linarith
      _ ≤ J^2 := J2
      _ ≤ Real.sqrt B := Bs
      _ ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg B) ms
  constructor
  · have H := mul_le_mul_of_nonneg_right hA40 (Real.sqrt_nonneg m)
    rw [show Real.sqrt m*Real.sqrt B*Real.sqrt m = m*Real.sqrt B by
      rw [mul_comm (Real.sqrt m) (Real.sqrt B),mul_assoc,← pow_two,Real.sq_sqrt (by linarith : 0≤m)]
      ring] at H
    nlinarith only [H]
  · calc
      _ = 20*A₀*(etaR*Real.sqrt m) := by ring
      _ ≤ 20*A₀*(8*Real.sqrt J) := mul_le_mul_of_nonneg_left etaSize (by positivity)
      _ = (160*A₀)*Real.sqrt J := by ring
      _ ≤ J*Real.sqrt J := mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg J)
      _ ≤ J^2 := by nlinarith only [mul_le_mul_of_nonneg_left Js Jn]
      _ ≤ _ := Bs

/-- All numerical choices in the original logarithmic-rate proof, with
one-colour exponent k and prefactor K only. No conditioning on m/r or
fixed tolerance. -/
theorem rate_upper_parameters (h k : ℕ) (hh : 0 < h)
    (K A₀ : ℝ) (hK : 1 ≤ K) (hA : 0 ≤ A₀) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J →
      let Q := 2+J
      let D := k+2
      let a := Q^D
      let x := Real.exp (J/(h:ℝ))
      let B := ⌊x/a⌋₊
      let g := (J-33)/(h:ℝ)
      let Ktail := Real.exp (32+(h:ℝ))*K^h*Q^(h*(k+1))
      let Klocal := K*Q^k*Real.exp (-(g-1))
      2 ≤ J ∧ 160*A₀ ≤ J ∧ 2 ≤ B ∧ J^4 ≤ (B:ℝ) ∧
      (B:ℝ) ≤ x/a ∧ x/a ≤ 2*(B:ℝ) ∧
      0 ≤ g-1 ∧ g-1 ≤ J ∧
      2*(B:ℝ)*Klocal ≤ 1/2 ∧ Ktail*(1/a)^h ≤ 1/2 ∧
      max (2*Ktail) ((4*Real.log 2*a)*a^(h-1)) ≤ Q^(D*h+1) := by
  have Kp : 0 < K := by linarith
  let D := k+2
  let C₀ := Real.exp (32+(h:ℝ))*K^h
  have Cpos : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨Jf,hJf,Hfloor⟩ := rate_block_floor h D hh
  let J₀ := max Jf (max 2 (max (33+(h:ℝ)) (max (160*A₀)
    (max (4*K*Real.exp 34) (max (2*C₀) (4*Real.log 2))))))
  refine ⟨J₀,hJf.trans_le (le_max_left _ _),?_⟩
  intro J hJ
  have H : Jf≤J ∧ 2≤J ∧ 33+(h:ℝ)≤J ∧ 160*A₀≤J ∧
      4*K*Real.exp 34≤J ∧ 2*C₀≤J ∧ 4*Real.log 2≤J := by
    simpa [J₀,max_le_iff] using hJ
  obtain ⟨Hf,H2,Hh,HA,HK,HC,HL⟩ := H
  let Q := 2+J
  let a := Q^D
  let x := Real.exp (J/(h:ℝ))
  let B := ⌊x/a⌋₊
  let g := (J-33)/(h:ℝ)
  let Ktail := C₀*Q^(h*(k+1))
  let Klocal := K*Q^k*Real.exp (-(g-1))
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast Nat.one_le_of_lt hh
  have Q1 : 1 ≤ Q := by dsimp[Q]; linarith
  have Qp : 0 < Q := by linarith
  have ap : 0 < a := by dsimp [a]; positivity
  have ⟨B2,BJ,Blo,Bhi⟩ := Hfloor J Hf
  change 2≤B at B2
  change J^4≤(B:ℝ) at BJ
  change (B:ℝ)≤x/a at Blo
  change x/a≤2*(B:ℝ) at Bhi
  have gu : 0 ≤ g-1 := by
    change 0 ≤ (J-33)/(h:ℝ)-1
    have H := (le_div_iff₀ hp).mpr (by linarith : (1:ℝ)*h≤J-33)
    linarith
  have gj : g-1≤J := by
    change (J-33)/(h:ℝ)-1≤J
    have H := (div_le_iff₀ hp).mpr (by nlinarith only [H2,mul_nonneg (show 0≤(h:ℝ)-1 by linarith) (show 0≤J by linarith)] : J-33≤J*(h:ℝ))
    linarith
  have e : x*Real.exp (-(g-1)) = Real.exp (33/(h:ℝ)+1) := by
    dsimp [x,g]
    rw [← Real.exp_add]
    congr 1
    ring
  have e34 : Real.exp (33/(h:ℝ)+1) ≤ Real.exp 34 := by
    apply Real.exp_le_exp.mpr
    have H := (div_le_iff₀ hp).mpr (by linarith : (33:ℝ)≤33*h)
    linarith
  have localSmall : 2*(B:ℝ)*Klocal ≤ 1/2 := by
    have Q2 : Q ≤ Q^2 := by nlinarith
    have hnum : 4*K*Real.exp 34 ≤ Q^2 := by dsimp [Q] at *; linarith
    calc
      _ ≤ 2*(x/a)*Klocal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Blo (by norm_num)) (by positivity)
      _ = (2*K)*(x*Real.exp (-(g-1)))*Q^k/(Q^k*Q^2) := by
        dsimp [a,D,Klocal]
        rw [pow_add]
        ring
      _ = (2*K)*Real.exp (33/(h:ℝ)+1)/Q^2 := by rw [e]; field_simp <;> ring
      _ ≤ (2*K)*Real.exp 34/Q^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e34 (by positivity)) (by positivity)
      _ ≤ _ := (div_le_iff₀ (by positivity : 0<Q^2)).mpr (by linarith)
  have QQh : Q ≤ Q^h := by
    simpa using pow_le_pow_right₀ Q1 (Nat.one_le_of_lt hh)
  have Qexp : D*h = h*(k+1)+h := by dsimp [D]; ring
  have tailSmall : Ktail*(1/a)^h ≤ 1/2 := by
    calc
      _ = C₀/Q^h := by
        dsimp [Ktail,a]
        rw [div_pow,one_pow,←pow_mul,Qexp,pow_add]
        field_simp
      _ ≤ _ := (div_le_iff₀ (pow_pos Qp h)).mpr (by dsimp [Q] at *; linarith)
  have final : max (2*Ktail) ((4*Real.log 2*a)*a^(h-1)) ≤ Q^(D*h+1) := by
    apply max_le
    · have expLe : h*(k+1)≤D*h := by rw [Qexp]; exact Nat.le_add_right _ _
      have powLe := pow_le_pow_right₀ Q1 expLe
      calc
        _ = (2*C₀)*Q^(h*(k+1)) := by dsimp[Ktail]; ring
        _ ≤ Q*Q^(D*h) := mul_le_mul (by dsimp [Q]; linarith) powLe (by positivity) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · have eq : ((4*Real.log 2*a)*a^(h-1)) = (4*Real.log 2)*a^h := by
        calc
          _ = (4*Real.log 2)*(a^(h-1)*a) := by ring
          _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_of_lt hh)]
      rw [eq,show a^h=Q^(D*h) by dsimp [a]; rw [pow_mul],pow_succ]
      have H := mul_le_mul_of_nonneg_right (show 4*Real.log 2≤Q by dsimp [Q]; linarith) (pow_nonneg Qp.le (D*h))
      simpa [mul_comm] using H
  exact ⟨H2,HA,B2,BJ,Blo,Bhi,gu,gj,localSmall,tailSmall,final⟩

end Vale.CompanionLarge
