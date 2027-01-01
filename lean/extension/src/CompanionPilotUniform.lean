import CompanionPilotBridge
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators

noncomputable def pilotEntropyConstant (C : ℝ) (v : ℕ) : ℝ :=
  4+2*Real.log (fullSupK C v)+64*(v:ℝ)+2*(2*(v:ℝ)*Real.log 16)
noncomputable def chainErrorCoeff (C : ℝ) (v : ℕ) : ℝ :=
  4*Real.sqrt (pilotSizeConstant C v*pilotEntropyConstant C v)
noncomputable def chainShiftFactor (C : ℝ) (v : ℕ) : ℝ :=
  max 1 (pilotSizeConstant C v/4)
noncomputable def pilotUniformError (C : ℝ) (v : ℕ) : ℝ :=
  8*pilotCountError C v+chainShiftFactor C v*(48*chainErrorCoeff C v+768)
noncomputable def oneColourConst (C : ℝ) (v : ℕ) : ℝ :=
  12+fullSupK C v*Real.exp (pilotUniformError C v)

theorem pilotEntropy_pos (C : ℝ) (v : ℕ) : 0<pilotEntropyConstant C v := by
  have l0 := Real.log_nonneg (fullSupK_one C v)
  have q0 : 0≤2*(v:ℝ)*Real.log 16 := by positivity
  unfold pilotEntropyConstant
  linarith [show (0:ℝ)≤v from Nat.cast_nonneg v]

/-- The pilot's near net has polynomial cardinality in Q=2+J,
independent of the sample size or mean. -/
theorem pilot_netK_bound (C : ℝ) (v : ℕ) {Q : ℝ} (hQ : 1≤Q) :
    chainNetK C (1/Q^8) v ≤ fullSupK C v*Q^(16*v) := by
  have Qp : 0<Q := by linarith
  have K1 := fullSupK_one C v
  have pow1 : 1≤Q^(16*v) := one_le_pow₀ hQ
  unfold chainNetK
  apply max_le
  · nlinarith [mul_nonneg (sub_nonneg.mpr K1) (by linarith : 0≤Q^(16*v))]
  · have eq : (4*(v:ℝ)+3)/(1/Q^8)=(4*(v:ℝ)+3)*Q^8 := by field_simp
    rw [eq]
    have pE : ((Q^8)^v)^2=Q^(16*v) := by rw [← pow_mul,← pow_mul]; congr 1; omega
    calc
      _ = ((C*(4*(v:ℝ)+3)^v)^2)*Q^(16*v) := by
        rw [←pE]
        simp only [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem pilot_netB_bound (C : ℝ) (v : ℕ) {J : ℝ} (hJ : 2≤J) :
    chainNetB C (1/(2+J)^8) (3*J) v ≤ pilotEntropyConstant C v*J := by
  let Q := 2+J
  let K0 := fullSupK C v
  let K := chainNetK C (1/Q^8) v
  let q : ℝ := 2*(v:ℝ)*Real.log 16
  have Q1 : 1≤Q := by dsimp [Q]; linarith
  have Qp : 0<Q := by linarith
  have K0p : 0<K0 := lt_of_lt_of_le zero_lt_one (fullSupK_one C v)
  have Kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have a0 : 0≤Real.log K0 := Real.log_nonneg (fullSupK_one C v)
  have q0 : 0≤q := by dsimp [q]; positivity
  have lQ : Real.log Q≤2*J := (Real.log_le_sub_one_of_pos Qp).trans (by dsimp [Q]; linarith)
  have H := Real.log_le_log Kp (pilot_netK_bound C v Q1)
  change Real.log K≤Real.log (K0*Q^(16*v)) at H
  rw [Real.log_mul K0p.ne' (pow_ne_zero _ Qp.ne'),Real.log_pow] at H
  have hlog : Real.log K≤Real.log K0+32*(v:ℝ)*J := by
    push_cast at H
    nlinarith only [H,mul_le_mul_of_nonneg_left lQ (show 0≤16*(v:ℝ) by positivity)]
  change 3*J+2*Real.log K+2*q+1 ≤ (4+2*Real.log K0+64*(v:ℝ)+2*q)*J
  nlinarith only [hlog,hJ,mul_nonneg (sub_nonneg.mpr (show 1≤J by linarith)) a0,
    mul_nonneg (sub_nonneg.mpr (show 1≤J by linarith)) q0]

/-- Uniform deterministic pilot-chain error after inserting actual
near-net cardinality and actual good pilot size. -/
theorem pilotChainError_uniform {h : ℕ} (hh : 2≤h) (C m J lam M : ℝ) (v : ℕ)
    (hm : 0≤m) (hJ : 2≤J) (hl : 0≤lam) (hM : 0≤M)
    (size : M≤pilotSizeConstant C v*m*h) (hUpper : (h:ℝ)≤2*(2+J)^4)
    (lambdaSize : lam*Real.sqrt m≤24*Real.sqrt J*Real.log (2+J))
    (shiftSize : (lam-eta (h:ℝ) lam)*m≤192*J*Real.log (2+J)) :
    pilotChainError h C (1/(2+J)^8) (3*J) lam M v ≤
      chainShiftFactor C v*(48*chainErrorCoeff C v+768) := by
  let Q := 2+J
  let S := pilotSizeConstant C v
  let E := pilotEntropyConstant C v
  let x := chainErrorCoeff C v
  let a := chainShiftFactor C v
  let δ : ℝ := 1/Q^8
  have Qp : 0<Q := by dsimp [Q]; linarith
  have δp : 0<δ := by dsimp [δ]; positivity
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr (by omega)
  have Sp := pilotSizeConstant_pos C v
  have Ep := pilotEntropy_pos C v
  have xn : 0≤x := by dsimp [x,chainErrorCoeff]; positivity
  have a1 : 1≤a := le_max_left _ _
  have aS : S/4≤a := le_max_right _ _
  have B0 : 0≤chainNetB C δ (3*J) v := by
    have Kl : 0≤Real.log (chainNetK C δ v) := Real.log_nonneg (le_max_left _ _)
    have q0 : 0≤2*(v:ℝ)*Real.log 16 := by positivity
    unfold chainNetB; linarith
  have Bbound := pilot_netB_bound C v hJ
  have sq : 2*Real.sqrt (4*δ*M*chainNetB C δ (3*J) v) ≤
      x*Real.sqrt (m*(h:ℝ)*δ*J) := by
    have H : 4*δ*M*chainNetB C δ (3*J) v ≤ 4*δ*(S*m*h)*(E*J) := by
      apply mul_le_mul _ Bbound B0 (by positivity)
      exact mul_le_mul_of_nonneg_left size (by positivity)
    have Hs := Real.sqrt_le_sqrt H
    have eq : 4*δ*(S*m*h)*(E*J)=4*(S*E)*(m*(h:ℝ)*δ*J) := by ring
    rw [eq,Real.sqrt_mul (by positivity : 0≤4*(S*E)),Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at Hs
    have sqrt4 : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [sqrt4] at Hs
    change _ ≤ 4*Real.sqrt (S*E)*Real.sqrt (m*(h:ℝ)*δ*J)
    linarith
  have etal := (eta_bounds (b := (h:ℝ)) (by exact_mod_cast hh) hl).2.2.1
  let y := (lam-eta (h:ℝ) lam)*m*δ
  have yn : 0≤y := by dsimp [y]; positivity
  have shift : (lam-eta (h:ℝ) lam)*δ*M/h ≤ S*y := by
    apply (div_le_iff₀ hp).2
    have H := mul_le_mul_of_nonneg_left size (mul_nonneg (sub_nonneg.mpr etal) δp.le)
    dsimp [y]; convert H using 1 <;> ring
  have sx : x*lam*Real.sqrt (m*(h:ℝ)*δ*J)+4*y≤48*x+768 := by
    have H := pilot_net_error_size hp.le hl hm hJ xn hUpper lambdaSize shiftSize
    dsimp [δ,Q,y] at *
    convert H using 1 <;> ring
  have term0 : 0≤x*lam*Real.sqrt (m*(h:ℝ)*δ*J) := by positivity
  have H1 := mul_le_mul_of_nonneg_left sq hl
  have H2 : x*lam*Real.sqrt (m*(h:ℝ)*δ*J)+S*y ≤ a*(x*lam*Real.sqrt (m*(h:ℝ)*δ*J)+4*y) := by
    have Hx := mul_le_mul_of_nonneg_right a1 term0
    have Hy := mul_le_mul_of_nonneg_right (show S≤4*a by linarith) yn
    nlinarith only [Hx,Hy]
  change lam*(2*Real.sqrt (4*δ*M*chainNetB C δ (3*J) v))+
    (lam-eta (h:ℝ) lam)*δ*M/h ≤ _
  calc
    _ ≤ x*lam*Real.sqrt (m*(h:ℝ)*δ*J)+S*y := by nlinarith only [H1,shift]
    _ ≤ _ := H2
    _ ≤ _ := mul_le_mul_of_nonneg_left sx (by linarith)

open Classical in
/-- Recolouring by a permutation preserves the exact one-colour
supremum distribution. -/
theorem oneColour_zero_equiv {n b : ℕ} (bp : 0<b)
    (F : Finset (Finset (Fin n))) (c : Fin b) (lam u : ℝ) :
    avg (fun w : Fin n→Fin b => if ∃ H∈F,u≤score H c w lam then (1:ℝ) else 0) =
    avg (fun w : Fin n→Fin b => if ∃ H∈F,u≤score H (⟨0,bp⟩:Fin b) w lam then (1:ℝ) else 0) := by
  let p := Equiv.swap c (⟨0,bp⟩:Fin b)
  let W := (Equiv.refl (Fin n)).arrowCongr p
  have point (H : Finset (Fin n)) (w : Fin n→Fin b) :
      score H c w lam=score H (⟨0,bp⟩:Fin b) (W w) lam := by
    unfold score hits
    have eq : H.filter (fun j=>w j=c) = H.filter (fun j=>W w j=⟨0,bp⟩) := by
      ext j
      simp only [mem_filter, W,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_symm,Equiv.refl_apply]
      have he : p c=(⟨0,bp⟩:Fin b) := Equiv.swap_apply_left _ _
      rw [← he,p.injective.eq_iff]
    rw [eq]
  simp_rw [point]
  unfold avg
  rw [Equiv.sum_comp W (fun w=>if ∃ H∈F,u≤score H (⟨0,bp⟩:Fin b) w lam then (1:ℝ) else 0)]

open Classical in
/-- Uniform one-colour bound (paper's Lemma 6 mechanism) for a
polynomial-growth family containing the full trace. All probability
bounds are from the actual iid word experiment. -/
theorem oneColour_uniform_fixedPilot {n b h : ℕ} (hb : h≤b) (hh : 2≤h)
    (F : Finset (Finset (Fin n))) (full : univ∈F)
    (C m J lam u : ℝ) (v : ℕ) (hv : 0<v) (hC : 0≤C)
    (hJ : 2≤J) (Jm : J≤2*m) (hl : 0≤lam) (hu : 0≤u) (huJ : u≤J)
    (low : m/2≤(n:ℝ)/b) (high : (n:ℝ)/b≤2*m)
    (hbig : h=b ∨ (2+J)^4≤(h:ℝ)) (hUpper : (h:ℝ)≤2*(2+J)^4)
    (size : ∀ a : ℝ,2≤a → eta a lam*Real.sqrt m≤8*Real.sqrt J)
    (lambdaSize : lam*Real.sqrt m≤24*Real.sqrt J*Real.log (2+J))
    (shiftSize : ∀ a : ℝ,2≤a → (lam-eta a lam)*m≤192*J*Real.log (2+J))
    (growth : PolynomialGrowth F C v) (c : Fin b) :
    avg (fun w : Fin n→Fin b => if ∃ H∈F,u≤score H c w lam then (1:ℝ) else 0)
      ≤ oneColourConst C v*(2+J)^(16*v)*Real.exp (-u) := by
  have hp : 0<h := by omega
  have bp : 0<b := by omega
  have hr : (2:ℝ)≤h := by exact_mod_cast hh
  have br : (h:ℝ)≤b := by exact_mod_cast hb
  have mp : 0<m := by linarith
  let Q := 2+J
  let δ := 1/Q^8
  have Q1 : 1≤Q := by dsimp [Q]; linarith
  have δp : 0<δ := by dsimp [δ,Q]; positivity
  have δ1 : δ≤1 := by
    dsimp [δ]; exact (div_le_one (by positivity)).2 (one_le_pow₀ Q1)
  let S := pilotSizeConstant C v
  let Cp := 8*pilotCountError C v
  let Cc := chainShiftFactor C v*(48*chainErrorCoeff C v+768)
  let epsP := 10*Real.exp (-3*J)
  let epsC := 2*Real.exp (-3*J)
  let M := chainNetK C δ v
  let good (A : Finset (Fin n)) := pilotGood F b h C v m J A ∧ (h=b → A=univ)
  letI : DecidablePred good := fun A => Classical.propDecidable (good A)
  have pilotExcept : (∑ A : Finset (Fin n), if ¬good A then pilotWeight b h A else 0)≤epsP := by
    have H := pilot_good_probability hb hh F full C m J v hv hC hJ Jm low high hbig growth
    rw [pilotWeight_event hb bp hp (pilotGood F b h C v m J)] at H
    rw [pilotWeight_event hb bp hp good]
    have eq (w : Fin n→Fin b) : good (pilotSet h w) ↔ pilotGood F b h C v m J (pilotSet h w) := by
      constructor
      · exact fun h => h.1
      · intro hg
        refine ⟨hg,fun he=>?_⟩
        ext j; simp [pilotSet,he,(w j).isLt]
    simp_rw [eq]; exact H
  have drift (A : Finset (Fin n)) (hg : good A) (H : Finset (Fin n)) (hH : H∈F) :
      eta (b:ℝ) lam*(H.card:ℝ)/b≤eta (h:ℝ) lam*(A∩H).card/h+Cp := by
    rcases hbig with he|hb4
    · have heA := hg.2 he
      rw [he,heA,univ_inter]
      exact le_add_of_nonneg_right (by dsimp [Cp]; positivity [pilotCountError_nonneg C v])
    · exact pilot_drift_from_sampling hr br hl mp.le hJ hb4
        (pilotCountError_nonneg C v) (Nat.cast_nonneg _) (size b (hr.trans br))
        (hg.1.2 H hH)
  have data (A : Finset (Fin n)) := pilot_chain_data hh F full A C δ (3*J) lam v hv hC δp δ1 (by linarith) hl growth
  let net (A : Finset (Fin n)) := (data A).choose
  let bad (A : Finset (Fin n)) := ((data A).choose_spec.2).choose
  have netCount (A : Finset (Fin n)) (_ : good A) : ((net A).card:ℝ)≤M := (data A).choose_spec.1
  have chainExcept (A : Finset (Fin n)) (_ : good A) :
      onPilotAvg (fun f=>if bad A f then (1:ℝ) else 0)≤epsC :=
    by simpa only [bad,epsC,neg_mul] using ((data A).choose_spec.2).choose_spec.1
  have approx (A : Finset (Fin n)) (hg : good A) (f : ↥A→Fin h) (hf : ¬bad A f)
      (H : Finset (Fin n)) (hH : H∈F) :
      ∃ X∈net A, pilotScore A H f hp lam≤pilotScore A X f hp lam+Cc := by
    obtain ⟨X,hX,err⟩ := ((data A).choose_spec.2).choose_spec.2 f hf H hH
    have eb := pilotChainError_uniform hh C m J lam (A.card:ℝ) v mp.le hJ hl (Nat.cast_nonneg _)
      hg.1.1 hUpper lambdaSize (shiftSize h hr)
    exact ⟨X,hX,err.trans (add_le_add_right eb _)⟩
  rw [oneColour_zero_equiv bp F c lam u]
  have tail := pilot_supremum_from_deviations hb bp hp F lam u Cp Cc epsP epsC M
    good net bad (by dsimp [epsC]; positivity) (by dsimp [M,chainNetK]; positivity)
    pilotExcept drift netCount chainExcept approx
  refine tail.trans ?_
  have Kpoly : M≤fullSupK C v*Q^(16*v) := pilot_netK_bound C v Q1
  have ex : Real.exp (-3*J)≤Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have qpow : 1≤Q^(16*v) := one_le_pow₀ Q1
  have eq : Real.exp (-(u-Cp-Cc))=Real.exp (-u)*Real.exp (pilotUniformError C v) := by
    rw [← Real.exp_add]; congr 1; dsimp [Cp,Cc,pilotUniformError]; ring
  rw [eq]
  change epsP+epsC+M*(Real.exp (-u)*Real.exp (pilotUniformError C v))≤_
  calc
    _ ≤ 12*Real.exp (-u)+(fullSupK C v*Q^(16*v))*(Real.exp (-u)*Real.exp (pilotUniformError C v)) := by
      apply add_le_add
      · dsimp [epsP,epsC]; linarith
      · exact mul_le_mul_of_nonneg_right Kpoly (by positivity)
    _ ≤ (12*Real.exp (-u))*Q^(16*v)+(fullSupK C v*Q^(16*v))*(Real.exp (-u)*Real.exp (pilotUniformError C v)) := by
      exact add_le_add_left (le_mul_of_one_le_right (show 0≤12*Real.exp (-u) by positivity) qpow) _
    _ = _ := by dsimp [oneColourConst,Q]; ring

open Classical in
/-- Choose the paper's actual pilot size. Unlike the manuscript's
asymptotic notation, the explicit bound holds already for J≥2. -/
theorem oneColour_uniform {n b : ℕ} (hb : 2≤b)
    (F : Finset (Finset (Fin n))) (full : univ∈F)
    (C m J lam u : ℝ) (v : ℕ) (hv : 0<v) (hC : 0≤C)
    (hJ : 2≤J) (Jm : J≤2*m) (hl : 0≤lam) (hu : 0≤u) (huJ : u≤J)
    (low : m/2≤(n:ℝ)/b) (high : (n:ℝ)/b≤2*m)
    (size : ∀ a : ℝ,2≤a → eta a lam*Real.sqrt m≤8*Real.sqrt J)
    (lambdaSize : lam*Real.sqrt m≤24*Real.sqrt J*Real.log (2+J))
    (shiftSize : ∀ a : ℝ,2≤a → (lam-eta a lam)*m≤192*J*Real.log (2+J))
    (growth : PolynomialGrowth F C v) (c : Fin b) :
    avg (fun w : Fin n→Fin b => if ∃ H∈F,u≤score H c w lam then (1:ℝ) else 0)
      ≤ oneColourConst C v*(2+J)^(16*v)*Real.exp (-u) := by
  let Q := 2+J
  let k := ⌈Q^4⌉₊
  let h := min b k
  have Q4 : 4≤Q := by dsimp [Q]; linarith
  have Qp : 0<Q := by linarith
  have kl : Q^4≤(k:ℝ) := Nat.le_ceil _
  have ku : (k:ℝ)<Q^4+1 := Nat.ceil_lt_add_one (by positivity)
  have Qpow : (256:ℝ)≤Q^4 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) Q4 4
    norm_num at H
    exact H
  have k2 : 2≤k := by
    have H : (2:ℝ)≤k := by linarith
    exact_mod_cast H
  have hh : 2≤h := le_min hb k2
  have hb' : h≤b := min_le_left _ _
  have hUpper : (h:ℝ)≤2*Q^4 := by
    have H : (h:ℝ)≤k := Nat.cast_le.mpr (min_le_right _ _)
    linarith
  have hbig : h=b ∨ Q^4≤(h:ℝ) := by
    by_cases hc : b≤k
    · exact Or.inl (min_eq_left hc)
    · exact Or.inr (by change Q^4≤(min b k:ℕ); rw [min_eq_right (le_of_not_ge hc)]; exact kl)
  exact oneColour_uniform_fixedPilot hb' hh F full C m J lam u v hv hC hJ Jm hl hu huJ
    low high hbig hUpper size lambdaSize shiftSize growth c

end Vale.CompanionUpper
