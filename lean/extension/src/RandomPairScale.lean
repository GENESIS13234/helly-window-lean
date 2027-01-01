import RandomPairLargeGrid
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

/-- The exact value of the small-deviation exponent implies the number of
cells at scale q≲n/L² is O(n). This is unconditional algebra. -/
theorem small_pair_ratio_power (d n:ℕ) (hd:0<d) (hn:0<n) (L:ℝ) (hL:0<L)
    (hsmall:(n:ℝ)^(Vale.Companion.alpha d)≤L) :
    ((n:ℝ)/L^2)^d≤n := by
  let m:ℝ := n
  let a := Vale.Companion.alpha d
  have hm:0<m := by dsimp [m];exact_mod_cast hn
  have hd':(0:ℝ)<d := by exact_mod_cast hd
  have ha : a*2+1/(d:ℝ)=1 := by dsimp [a,Vale.Companion.alpha];field_simp;ring
  change m^a≤L at hsmall
  have hL2 : m^(a*2)≤L^2 := by
    rw [Real.rpow_mul hm.le,Real.rpow_ofNat]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) hsmall _
  have hratio : m/L^2≤m^(1/(d:ℝ)) := by
    apply (div_le_iff₀ (by positivity : 0<L^2)).mpr
    calc
      _ = m^(a*2+1/(d:ℝ)) := by rw [ha,Real.rpow_one]
      _ = m^(a*2)*m^(1/(d:ℝ)) := Real.rpow_add hm _ _
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hm.le _)
  have h := pow_le_pow_left₀ (by positivity : 0≤m/L^2) hratio d
  rw [← Real.rpow_mul_natCast hm.le,one_div,mul_comm,mul_inv_cancel₀ hd'.ne',Real.rpow_one] at h
  exact h

/-- Scale-assembly lemma for random pairs. The sole displayed extra
assumption is the fixed-D full-trace rejection probability for bounded
ratio; the whole large-ratio branch is proved in this module. -/
theorem random_pair_assemble
    (bounded : ∀ D:ℝ,0<D→∃ c:ℝ,0<c ∧ c≤1 ∧ ∃ n₀:ℕ,∀ n≥n₀,∀ {d:ℕ}
      (x:Fin n→ED d) (L:ℝ), L≤D*Real.sqrt n →
      signCapProbability x L ≤ 1-c)
    (d:ℕ) (hd:2≤d) (D:ℝ) (hD:0<D) :
    ∃ c:ℝ,0<c ∧ ∃ n₀:ℕ,∀ n≥n₀,∀ L:ℝ,
      0<n → 0<L → (n:ℝ)^(Vale.Companion.alpha d)≤L → L≤D*Real.sqrt n →
      (Vale.Companion.cubePlacementMeasure d n).real
        {P | Real.exp (-c*((n:ℝ)/L^2)^d)<signCapProbability (fun i=>WithLp.toLp 2 (P i)) L}
        ≤ Real.exp (-c*n) := by
  obtain ⟨C,hC,hlarge⟩ := random_pair_large_grid d (by omega)
  obtain ⟨c₀,hc₀,hc₁,n₀,hbounded⟩ := bounded D hD
  let p₀ := 1/(2:ℝ)^(d+1)
  let R := (3:ℝ)^d
  let γ := min (min 1 (p₀^2/16)) (p₀/(768*R*C))
  have hp₀:0<p₀ := by dsimp [p₀];positivity
  have hR:0<R := by dsimp [R];positivity
  have hγ:0<γ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hγ1:γ≤1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ2:γ≤p₀^2/16 := (min_le_left _ _).trans (min_le_right _ _)
  have hγ3:γ≤p₀/(768*R*C) := min_le_right _ _
  let T₀ := 2*(192*R+2)/γ
  have hT₀:0<T₀ := by dsimp [T₀];positivity
  let cLarge := (γ/2)^d/(192*R)
  let cSmall := c₀/T₀^d
  let c := min (min cLarge cSmall) (p₀^2/16)
  have hc:0<c := lt_min (lt_min (by dsimp [cLarge];positivity) (by dsimp [cSmall];positivity)) (by positivity)
  have hcL:c≤cLarge := (min_le_left _ _).trans (min_le_left _ _)
  have hcS:c≤cSmall := (min_le_left _ _).trans (min_le_right _ _)
  have hcO:c≤p₀^2/16 := min_le_right _ _
  refine ⟨c,hc,n₀,?_⟩
  intro n hn L hn0 hL hsmall hupper
  let T := (n:ℝ)/L^2
  have hT:0<T := by dsimp [T];positivity
  have hTd : T^d≤n := small_pair_ratio_power d n (by omega) hn0 L hL hsmall
  let ν := Vale.Companion.cubePlacementMeasure d n
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d) := cube_placement_product d n
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  by_cases hlargeT : T₀≤T
  · let q := ⌊γ*T⌋₊
    have hqlo : γ*T<(q:ℝ)+1 := Nat.lt_floor_add_one _
    have hqhi : (q:ℝ)≤γ*T := Nat.floor_le (by positivity)
    have hγT : 2*(192*R+2)≤γ*T := by
      have h := mul_le_mul_of_nonneg_left hlargeT hγ.le
      dsimp [T₀] at h
      rw [show γ*(2*(192*R+2)/γ)=2*(192*R+2) by field_simp] at h
      exact h
    have hq2 : (2:ℝ)≤γ*T := by linarith
    have hqpos : 0<q := by
      have h : (0:ℝ)<q := by linarith
      exact_mod_cast h
    have hqhalf : γ*T/2≤q := by linarith
    have hqpow : (γ/2)^d*T^d≤(q:ℝ)^d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hqbig : 192*R≤(q:ℝ)^d := by
      have hqR : 192*R≤(q:ℝ) := by linarith
      have h1:(1:ℝ)≤q := by exact_mod_cast hqpos
      have h := pow_le_pow_right₀ h1 (show 1≤d by omega)
      rw [pow_one] at h
      exact hqR.trans h
    have hqMd : (q:ℝ)^d≤γ*n := by
      calc
        _ ≤ (γ*T)^d := pow_le_pow_left₀ (by positivity) hqhi _
        _ = γ^d*T^d := by rw [mul_pow]
        _ ≤ γ*T^d := mul_le_mul_of_nonneg_right (by
          have h:=pow_le_pow_of_le_one hγ.le hγ1 (show 1≤d by omega)
          simpa using h) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hTd hγ.le
    have hcrit : C*q*L^2 < p₀*n/(384*R) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqhi hC.le)
        (show 0≤L^2 by positivity)
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ3 hC.le)
        (show (0:ℝ)≤n by positivity)
      have hEq : C*(γ*T)*L^2 = C*γ*n := by dsimp [T];field_simp
      rw [hEq] at h
      have hEq' : C*(p₀/(768*R*C))*n=p₀*n/(768*R) := by field_simp
      rw [hEq'] at h'
      exact (h.trans h').trans_lt (by
        apply div_lt_div_of_pos_left (by positivity) (by positivity)
        linarith)
    have hmain := hlarge n q L hn0 hqpos hL hcrit
    have hPbound : 2*Real.exp (-(q:ℝ)^d/(96*R))≤Real.exp (-c*T^d) := by
      calc
        _ ≤ Real.exp ((q:ℝ)^d/(192*R))*Real.exp (-(q:ℝ)^d/(96*R)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have h := Real.add_one_le_exp ((q:ℝ)^d/(192*R))
          have hh : 1≤(q:ℝ)^d/(192*R) := (le_div_iff₀ (by positivity)).mpr (by simpa using hqbig)
          linarith
        _ = Real.exp (-(q:ℝ)^d/(192*R)) := by rw [← Real.exp_add];congr 1;ring
        _ ≤ Real.exp (-cLarge*T^d) := by
          apply Real.exp_le_exp.mpr
          dsimp [cLarge]
          have h:=div_le_div_of_nonneg_right hqpow (show 0≤192*R by positivity)
          convert neg_le_neg h using 1 <;> ring
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcL (show 0≤T^d by positivity)])
    have hErr : (2:ℝ)^(q^d)*Real.exp (-(p₀^2)*(n:ℝ)/8)≤Real.exp (-c*n) := by
      calc
        _ ≤ (Real.exp 1)^(q^d)*Real.exp (-(p₀^2)*(n:ℝ)/8) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _) (Real.exp_pos _).le
        _ = Real.exp ((q:ℝ)^d-p₀^2*n/8) := by
          rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_pow];congr 1;ring
        _ ≤ Real.exp (- (p₀^2/16)*n) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hqMd,mul_le_mul_of_nonneg_right hγ2 (show (0:ℝ)≤n by positivity)]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcO (show (0:ℝ)≤n by positivity)])
    apply le_trans _ hErr
    apply le_trans _ hmain
    apply measureReal_mono _ (measure_ne_top ν _)
    intro P hP
    exact hPbound.trans_lt hP
  · have hcT:c*T^d≤c₀ := by
      apply le_trans (mul_le_mul_of_nonneg_right hcS (by positivity))
      dsimp [cSmall]
      have h := pow_le_pow_left₀ hT.le (le_of_not_ge hlargeT) d
      calc
        _ ≤ (c₀/T₀^d)*T₀^d := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)
    have hP (P:Fin n→Vale.Companion.Point d) : signCapProbability (fun i=>WithLp.toLp 2 (P i)) L≤Real.exp (-c*T^d) :=
      (hbounded n hn (fun i=>WithLp.toLp 2 (P i)) L hupper).trans
        ((by linarith [Real.add_one_le_exp (-c₀)] : 1-c₀≤Real.exp (-c₀)).trans
         (Real.exp_le_exp.mpr (by rw [neg_mul];exact neg_le_neg hcT)))
    have he : {P:Fin n→Vale.Companion.Point d | Real.exp (-c*T^d)<signCapProbability (fun i=>WithLp.toLp 2 (P i)) L}=∅ := by
      ext P;simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];exact not_lt_of_ge (hP P)
    change ν.real _≤_
    rw [he]
    simp
    positivity
end
end Vale.CompanionSmall
