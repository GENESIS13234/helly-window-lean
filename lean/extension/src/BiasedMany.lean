import FairMany
import BiasedRestriction
namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem mask_sign_total {n:ℕ} (mask:Fin n→Bool) :
    ∑ i:Fin n,signValue (mask i) = 2*((maskSupport mask).card:ℝ)-n := by
  have eq (i:Fin n) : signValue (mask i)=2*(if mask i=true then (1:ℝ) else 0)-1 := by
    cases mask i <;> norm_num [signValue]
  simp_rw [eq,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_boole,maskSupport]
  ring

theorem full_strict_trace {d n:ℕ} (P:Fin n→Vale.Companion.Point d) :
    univ∈halfspaceFamily P := by
  apply (mem_halfspaceFamily P univ).mpr
  refine ⟨0,-1,?_⟩
  simp

/-- Arbitrary rational Bernoulli split has many simultaneous low-error
colourings in the exact entropy regime. This uses actual binary-digit
law and size-proportional budget on the pending labels. -/
theorem biased_many_colorings (d:ℕ) (hd:2≤d) :
    ∃ Q C B:ℝ,0<Q ∧ 0<C ∧ 0<B ∧
      ∀ n:ℕ, ∀ P:Fin n→Vale.Companion.Point d,
        ∀ z:ℝ,1≤z → Q*z≤n →
          ∀ l:ℕ,0<l → ∀ q:ℕ,q≤l →
            Real.exp (-C*z)≤biasedProb ((q:ℝ)/l)
              (goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l)
                (B*Real.sqrt n/z^beta d)) := by
  classical
  obtain ⟨Qf,Cf,Bf,hQf,hCf,hBf,HF⟩ := fair_many_colorings d hd
  obtain ⟨B0,hB0,HB⟩ := biased_trace_base d hd
  let Q := max Qf (4*Bf^2)
  have hQ:0<Q := hQf.trans_le (le_max_left _ _)
  let C := 4*(Cf+Real.log 2)
  have hC:0<C := by dsimp [C]; positivity
  let α := Vale.Companion.alpha d
  have hα:0<α := by
    dsimp [α,Vale.Companion.alpha]
    have h:(2:ℝ)≤d := by exact_mod_cast hd
    exact div_pos (by linarith) (by positivity)
  let ρ := (3/4:ℝ)^α
  have hρ : 0<ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ<1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let B := max B0 ((Bf/2)/(1-ρ))
  have hB : 0<B := hB0.trans_le (le_max_left _ _)
  have hB0le : B0≤B := le_max_left _ _
  have hreserve : Bf/2+B*ρ≤B := by
    have H := (div_le_iff₀ (sub_pos.mpr hρ1)).mp (show (Bf/2)/(1-ρ)≤B from le_max_right _ _)
    linarith
  refine ⟨Q,C,B,hQ,hC,hB,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P z hz hsize l hl q hq
    have hz0 : 0<z := zero_lt_one.trans_le hz
    have hnR : 0<(n:ℝ) := (mul_pos hQ hz0).trans_le hsize
    have hn : 0<n := by exact_mod_cast hnR
    have hlR : 0<(l:ℝ) := by exact_mod_cast hl
    let F := halfspaceFamily P
    let W := Real.sqrt (n:ℝ)/z^beta d
    have hW : 0<W := div_pos (Real.sqrt_pos.mpr hnR) (Real.rpow_pos_of_pos hz0 _)
    have hsizef : Qf*z≤n := (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0.le).trans hsize
    have hfair := HF n P z hz hsizef
    let Good := goodTrace F (Bf*W)
    have hfair' : Real.exp (-Cf*z)≤fairProb Good := by
      dsimp [Good,W,F]
      rw [←mul_div_assoc]
      exact hfair
    have hsmallWidth : Bf*W≤(n:ℝ)/2 := by
      have hzpow : 1≤z^beta d := Real.one_le_rpow hz (beta_positive d (by omega)).le
      have hWle : W≤Real.sqrt n := by dsimp [W]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [Real.sqrt_nonneg (n:ℝ)]
      have hBN : 4*Bf^2≤n := by
        have H := mul_le_mul_of_nonneg_right (le_max_right (Qf:ℝ) (4*Bf^2)) hz0.le
        nlinarith [mul_nonneg (sq_nonneg Bf) (sub_nonneg.mpr hz)]
      have hS : 2*Bf≤Real.sqrt n := by
        have hh := Real.sqrt_le_sqrt hBN
        rw [show 4*Bf^2=(2*Bf)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)] at hh
        exact hh
      have hm := mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg (n:ℝ))
      rw [Real.mul_self_sqrt hnR.le] at hm
      nlinarith [mul_le_mul_of_nonneg_left hWle hBf.le]
    let c : Bool := decide (l<2*q)
    let q' : ℕ := if c then 2*q-l else 2*q
    have hq' : q'≤l := by
      by_cases h:l<2*q <;> simp [q',c,h] <;> omega
    let p' := (q':ℝ)/l
    have hp0 : 0≤p' := by dsimp [p']; positivity
    have hp1 : p'≤1 := (div_le_one hlR).mpr (by dsimp [q']; exact_mod_cast hq')
    have hpEq : (q:ℝ)/l = (p'+fixedBit c)/2 := by
      dsimp [p',q',c,fixedBit]
      by_cases h:l<2*q
      · simp [h,Nat.cast_sub (show l≤2*q by omega)]
        field_simp
        ring
      · simp [h]
        ring
    let G := goodBiasedTrace F ((q:ℝ)/l) (B*W)
    let M : ℝ := Real.exp (-C*((3/4:ℝ)*z)-Real.log 2)
    have hM : 0<M := Real.exp_pos _
    have residual (mask:Fin n→Bool) (hm:Good mask) :
        M≤biasedProb p' (fun y=>G (mixWord c mask y)) := by
      let S := maskSupport mask
      let k := S.card
      have hT := hm univ (full_strict_trace P)
      rw [mask_sign_total] at hT
      have hk3 : (k:ℝ)≤(3/4:ℝ)*n := by
        have h := (abs_le.mp hT).2
        dsimp [k,S]
        linarith
      have hkn : k<n := by exact_mod_cast (show (k:ℝ)<n by linarith)
      let z' := z*(k:ℝ)/n
      have hz'0 : 0≤z' := div_nonneg (mul_nonneg hz0.le (Nat.cast_nonneg k)) hnR.le
      have hz'3 : z'≤(3/4)*z := by
        dsimp [z']
        apply (div_le_iff₀ hnR).mpr
        have H := mul_le_mul_of_nonneg_left hk3 hz0.le
        nlinarith
      let BR := B*W*ρ
      have hBR : 0≤BR := by positivity
      have hres : Real.exp (-C*z'-Real.log 2)≤biasedProb p'
          (goodBiasedRestricted F S p' BR) := by
        by_cases hk:k=0
        · have hS : S=∅ := card_eq_zero.mp hk
          have H : ∀ w:↥S→Bool,goodBiasedRestricted F S p' BR w := by
            intro w T hT
            have h0:IsEmpty ↥S := by rw [hS]; infer_instance
            letI := h0
            simpa using hBR
          have h1 : (1:ℝ)≤biasedProb p' (goodBiasedRestricted F S p' BR) := by
            rw [←biased_prob_true (I:=↥S) p']
            exact biased_prob_mono p' hp0 hp1 (fun w _=>H w)
          apply le_trans _ h1
          exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hC.le hz'0,Real.log_nonneg (by norm_num : 1≤(2:ℝ))])
        · have hk0 : 0<k := Nat.pos_of_ne_zero hk
          have hkR : 0<(k:ℝ) := by exact_mod_cast hk0
          have hz' : 0<z' := div_pos (mul_pos hz0 hkR) hnR
          let e : Fin k≃↥S := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe,k])).symm
          let P' (i:Fin k):=P (e i).val
          have hsize' : Q*z'≤k := by
            change Q*(z*(k:ℝ)/n)≤(k:ℝ)
            rw [←mul_div_assoc,←mul_assoc]
            exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (n:ℝ) (k:ℝ)] using mul_le_mul_of_nonneg_right hsize hkR.le)
          have hratio : (k:ℝ)/n≤3/4 := (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (3/4:ℝ) (n:ℝ)] using hk3)
          have hscale := residual_scale_identity d (by omega) (n:ℝ) (k:ℝ) z hnR hkR hz0
          have hscaled : Real.sqrt (k:ℝ)/z'^beta d≤W*ρ := by
            change Real.sqrt (k:ℝ)/(z*(k:ℝ)/n)^beta d≤_
            rw [hscale]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hkR.le hnR.le) hratio hα.le) hW.le
          by_cases hlarge:1≤z'
          · have HH := ih k hkn P' z' hlarge hsize' l hl q' hq'
            have Hmono : biasedProb p' (goodBiasedTrace (halfspaceFamily P') p' (B*Real.sqrt k/z'^beta d))≤
                biasedProb p' (goodBiasedTrace (halfspaceFamily P') p' BR) := by
              apply biased_prob_mono p' hp0 hp1
              intro w hw T hT
              have hh := mul_le_mul_of_nonneg_left hscaled hB.le
              exact (hw T hT).trans (by dsimp [BR]; convert hh using 1 <;> ring)
            apply le_trans _ (HH.trans (Hmono.trans (biased_restricted_trace_prob_lower P S e p' BR hp0 hp1)))
            exact Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)])
          · have HH := HB k P' l hl q' hq'
            have hsq : Real.sqrt (k:ℝ)≤Real.sqrt (k:ℝ)/z'^beta d := by
              have hpow : z'^beta d≤1 := Real.rpow_le_one hz'.le (le_of_not_ge hlarge)
                (beta_positive d (by omega)).le
              have hp : 0<z'^beta d := Real.rpow_pos_of_pos hz' _
              apply (le_div_iff₀ hp).mpr
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
            have hBR0 : B0*Real.sqrt (k:ℝ)≤BR := by
              calc
                _ ≤ B*Real.sqrt (k:ℝ) := mul_le_mul_of_nonneg_right hB0le (Real.sqrt_nonneg (k:ℝ))
                _ ≤ B*(Real.sqrt (k:ℝ)/z'^beta d) := mul_le_mul_of_nonneg_left hsq hB.le
                _ ≤ B*(W*ρ) := mul_le_mul_of_nonneg_left hscaled hB.le
                _ = _ := by dsimp [BR]; ring
            have Hmono : biasedProb p' (goodBiasedTrace (halfspaceFamily P') p' (B0*Real.sqrt k))≤
                biasedProb p' (goodBiasedTrace (halfspaceFamily P') p' BR) :=
              biased_prob_mono p' hp0 hp1 (fun w hw T hT=>(hw T hT).trans hBR0)
            apply le_trans _ (HH.trans (Hmono.trans (biased_restricted_trace_prob_lower P S e p' BR hp0 hp1)))
            rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
            exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC.le hz'0])
      apply le_trans _ (hres.trans _)
      · apply Real.exp_le_exp.mpr
        change -C*(3/4*z)-Real.log 2≤-C*z'-Real.log 2
        nlinarith [mul_le_mul_of_nonneg_left hz'3 hC.le]
      rw [biased_restricted_probability_eq_full]
      apply biased_prob_mono p' hp0 hp1
      intro y hy T hT
      have he := digit_trace_bound c p' hp0 hp1 T mask y (Bf*W) BR (hm T hT) (hy T hT)
      rw [←hpEq] at he
      apply he.trans
      dsimp [BR]
      nlinarith [mul_le_mul_of_nonneg_right hreserve hW.le]
    have point (mask:Fin n→Bool) :
        (if Good mask then M else 0)≤biasedProb p' (fun y=>G (mixWord c mask y)) := by
      by_cases h:Good mask
      · simpa [h] using residual mask h
      · simp [h,biased_prob_nonnegative p' hp0 hp1]
    have Hav := avg_mono_code point
    have eq : (fun mask:Fin n→Bool=>if Good mask then M else 0)=
        fun mask=>M*(if Good mask then 1 else 0) := by
      funext w
      by_cases h:Good w <;> simp [h]
    rw [eq,avg_mul_code] at Hav
    have hfair_eq : fairAvg (fun mask:Fin n→Bool=>if Good mask then (1:ℝ) else 0)=fairProb Good := by
      rw [fair_prob_sum]
      simp [fairAvg]
    rw [hfair_eq] at Hav
    have H := (mul_le_mul_of_nonneg_left hfair' hM.le).trans Hav
    have hExp : Real.exp (-C*z)≤M*Real.exp (-Cf*z) := by
      dsimp [M]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hz (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      dsimp [C]
      nlinarith
    have Hfinal := hExp.trans H
    rw [mul_div_assoc]
    change Real.exp (-C*z)≤biasedProb ((q:ℝ)/l) G
    rw [hpEq,biased_digit_law]
    exact Hfinal

end
end Vale.CompanionSmall
