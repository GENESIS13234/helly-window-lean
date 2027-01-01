import TreeSuccess
import PartialFull

namespace Vale.CompanionSmall
open Finset Vale.WindowLog
open scoped Classical
noncomputable section

/-- A single scale z=(L√m/s)^(2d) works throughout an arbitrarily large
balanced colour tree. In particular z≥1, so there is no sub-unit-scale
exception when s is a fixed multiple of sqrt m. -/
theorem small_tree_scale (d:ℕ) (hd:2≤d) {Q B D:ℝ}
    (hQ:0<Q) (hB:0<B) (hD:1≤D) :
    ∃ A J : ℝ, 0<A ∧ 0<J ∧
      ∀ m s:ℝ, 1≤m → 0<s → s≤m → A*Real.rpow m (Vale.Companion.alpha d)≤s →
        s≤D*Real.sqrt m →
        ∃ z:ℝ, 1≤z ∧ Q*z≤m/2 ∧
          40*smallNoise d B m z≤m ∧
          ((d:ℝ)+1)*20*smallNoise d B m z≤s/2 ∧
          z≤J*(m/s^2)^d := by
  let L : ℝ := 40*B*((d:ℝ)+1)+D+1
  let W : ℝ := 2*Q+2
  have lp:0<L := by dsimp [L]; positivity
  have wp:0<W := by dsimp [W]; positivity
  have W1:1≤W := by dsimp [W]; linarith
  have ld:D≤L := by
    dsimp [L]
    have h : 0≤40*B*((d:ℝ)+1) := by positivity
    linarith
  refine ⟨L*W,L^(2*d),by positivity,by positivity,?_⟩
  intro m s hm hs hsm ha hu
  let x := L*Real.sqrt m/s
  let z := x^(2*d)
  let β : ℝ := 1/(2*(d:ℝ))
  have mp:0<m := by linarith
  have ms:0<Real.sqrt m := Real.sqrt_pos.mpr mp
  have xp:0<x := by dsimp [x]; positivity
  have x1:1≤x := (le_div_iff₀ hs).mpr (by
    rw [one_mul]; exact hu.trans (mul_le_mul_of_nonneg_right ld ms.le))
  have z1:1≤z := one_le_pow₀ x1
  have dpos:0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have betaid : (Vale.Companion.alpha d)+β=1/2 := by
    dsimp [Vale.Companion.alpha,β]
    field_simp
    ring
  have powers : Real.rpow m (Vale.Companion.alpha d)*Real.rpow m β=Real.sqrt m := by
    change m^(Vale.Companion.alpha d)*m^β=_
    rw [←Real.rpow_add mp,betaid,Real.sqrt_eq_rpow]
  have hprod := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg mp.le β)
  have hxw : x*W≤Real.rpow m β := by
    have eq : L*W*Real.sqrt m≤s*Real.rpow m β := by
      calc
        _ = (L*W*Real.rpow m (Vale.Companion.alpha d))*Real.rpow m β := by rw [←powers]; ring
        _ ≤ _ := hprod
    dsimp [x]
    calc
      _ = L*W*Real.sqrt m/s := by ring
      _ ≤ _ := (div_le_iff₀ hs).mpr (by
        change L*W*Real.sqrt m ≤ Real.rpow m β*s
        rw [mul_comm (Real.rpow m β) s]
        exact eq)
  have powexp : β*((2*d:ℕ):ℝ)=1 := by
    dsimp [β]
    push_cast
    field_simp
  have xpow : (x*W)^(2*d)≤m := by
    have h:=pow_le_pow_left₀ (by positivity:0≤x*W) hxw (2*d)
    change (x*W)^(2*d)≤(m^β)^(2*d) at h
    calc
      _ ≤ (m^β)^(2*d) := h
      _ = m := by rw [←Real.rpow_natCast (m^β) (2*d),←Real.rpow_mul mp.le,powexp,Real.rpow_one]
  have WB : W≤W^(2*d) := by
    calc
      _ = W^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ W1 (by omega)
  have zW : z*W^(2*d)≤m := by
    dsimp [z]
    rw [←mul_pow]
    exact xpow
  have small : Q*z≤m/2 := by
    have h := mul_le_mul_of_nonneg_left ((show 2*Q≤W by dsimp [W];linarith).trans WB)
      (show 0≤z by linarith)
    nlinarith only [h,zW]
  have ez : Real.rpow z β=x := by
    change (x^(2*d))^β=x
    rw [←Real.rpow_natCast,←Real.rpow_mul xp.le,mul_comm,powexp,Real.rpow_one]
  have noise : smallNoise d B m z=B*s/L := by
    unfold smallNoise
    change B*Real.sqrt m/Real.rpow z β=_
    rw [ez]
    dsimp [x]
    field_simp
  have L40 : 40*B*((d:ℝ)+1)≤L := by dsimp [L]; linarith
  have eps : ((d:ℝ)+1)*20*smallNoise d B m z≤s/2 := by
    rw [noise]
    have h := mul_le_mul_of_nonneg_right L40 hs.le
    have h2 : (((d:ℝ)+1)*20*(B*s/L)) ≤ (s/2) := by
      rw [show ((d:ℝ)+1)*20*(B*s/L)=(((d:ℝ)+1)*20*B*s)/L by ring]
      apply (div_le_iff₀ lp).mpr
      nlinarith only [h]
    exact h2
  have pop : 40*smallNoise d B m z≤m := by
    have hdR : (2:ℝ)≤d := by exact_mod_cast hd
    have hd2 : (2:ℝ)≤(d:ℝ)+1 := by linarith
    have nn : 0≤20*smallNoise d B m z := by rw [noise]; positivity
    have hh := mul_le_mul_of_nonneg_right hd2 nn
    nlinarith only [hh,eps,hsm,hs]
  have zz : z=L^(2*d)*(m/s^2)^d := by
    dsimp [z,x]
    rw [pow_mul]
    rw [show (L*Real.sqrt m/s)^2=L^2*(m/s^2) by rw [div_pow,mul_pow,Real.sq_sqrt mp.le]; ring]
    rw [mul_pow,←pow_mul]
  exact ⟨z,z1,small,pop,by simpa using eps,zz.le⟩

end
end Vale.CompanionSmall
