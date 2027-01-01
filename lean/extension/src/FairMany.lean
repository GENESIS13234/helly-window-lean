import SharpSupportMass
import TraceBaseMass
import TraceRestriction
import FairScale
namespace Vale.CompanionSmall
open Finset Vale.CompanionPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Full fair-sign probability bound with a free code budget z≥1.
The sample-size hypothesis ensures the entropy cost of the partial
split is small enough; the residual budget scales exactly with size. -/
theorem fair_many_colorings (d:ℕ) (hd:2≤d) :
    ∃ Q C B:ℝ,0<Q ∧ 0<C ∧ 0<B ∧
      ∀ n:ℕ, ∀ P:Fin n→Vale.Companion.Point d,
        ∀ z:ℝ,1≤z → Q*z≤n →
          Real.exp (-C*z)≤fairProb (goodTrace (halfspaceFamily P) (B*Real.sqrt n/z^beta d)) := by
  classical
  obtain ⟨K,hK,HS⟩ := sharp_quantitative_support d hd
  obtain ⟨B0,hB0,HB⟩ := fair_trace_base d hd
  let ell := Real.log (21/20)
  have hell : 0<ell := Real.log_pos (by norm_num)
  let Q := max 40 (2*K/ell)
  have hQ : 0<Q := (by norm_num : (0:ℝ)<40).trans_le (le_max_left _ _)
  let a := 2*K+Real.log 8
  have ha : 0<a := by dsimp [a]; positivity
  let C := 4*(a+Real.log 2)
  have hC : 0<C := by dsimp [C]; positivity
  let α := Vale.Companion.alpha d
  have hα : 0<α := by
    dsimp [α,Vale.Companion.alpha]
    have h:(2:ℝ)≤d := by exact_mod_cast hd
    exact div_pos (by linarith) (by positivity)
  let ρ := (3/4:ℝ)^α
  have hρ : 0<ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ<1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let B := max B0 (16/(1-ρ))
  have hB : 0<B := hB0.trans_le (le_max_left _ _)
  have hbb : B0≤B := le_max_left _ _
  have hreserve : 16+B*ρ≤B := by
    have h := (div_le_iff₀ (sub_pos.mpr hρ1)).mp (show 16/(1-ρ)≤B from le_max_right _ _)
    linarith
  refine ⟨Q,C,B,hQ,hC,hB,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P z hz hsize
    have hz0 : 0<z := zero_lt_one.trans_le hz
    have hnR : (0:ℝ)<n := (mul_pos hQ hz0).trans_le hsize
    have hn : 0<n := by exact_mod_cast hnR
    have hn40 : 40≤n := by
      have hh : (40:ℝ)≤Q := le_max_left _ _
      have h' := mul_le_mul_of_nonneg_right hh hz0.le
      exact_mod_cast (show (40:ℝ)≤n by linarith)
    have hcode : 2*K*z≤(n:ℝ)*ell := by
      have hh := (div_le_iff₀ hell).mp (show 2*K/ell≤Q from le_max_right _ _)
      have h1 := mul_le_mul_of_nonneg_right hh hz0.le
      have h2 := mul_le_mul_of_nonneg_right hsize hell.le
      nlinarith
    obtain ⟨j,hj,hjwidth⟩ := arbitrary_central_scale d (by omega) z hz
    have hcodej : 2*K*(16:ℝ)^(d*j)≤(n:ℝ)*ell :=
      (mul_le_mul_of_nonneg_left hj (by positivity)).trans hcode
    obtain ⟨S,hS,hSmass⟩ := HS n hn40 j hcodej P
    let F := halfspaceFamily P
    let W := Real.sqrt (n:ℝ)/z^beta d
    have hW : 0<W := div_pos (Real.sqrt_pos.mpr hnR) (Real.rpow_pos_of_pos hz0 _)
    have hwidth : 4*Real.sqrt (n:ℝ)/(4:ℝ)^j ≤ 16*W := by
      have hp := Real.rpow_pos_of_pos hz0 (beta d)
      dsimp [W]
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0<(4:ℝ)^j) hp).mpr
      have hh := mul_le_mul_of_nonneg_left hjwidth (by positivity : 0≤4*Real.sqrt (n:ℝ))
      convert hh using 1 <;> ring
    have hmassS : Real.exp (-a*z)≤fairProb (goodRestricted F S (16*W)) := by
      rw [restricted_probability_eq_full,fair_prob_card,Fintype.card_fin]
      apply (le_div_iff₀ (by positivity)).mpr
      have hcost : 2*K*(16:ℝ)^(d*j)+Real.log 8≤a*z := by
        have h1 := mul_le_mul_of_nonneg_left hj (show 0≤2*K by positivity)
        have h2 := mul_le_mul_of_nonneg_left hz (Real.log_nonneg (by norm_num : (1:ℝ)≤8))
        dsimp [a]
        nlinarith
      have hγ : Real.exp (-a*z)≤Real.exp (-(2*K*(16:ℝ)^(d*j)))/8 := by
        rw [show Real.exp (-(2*K*(16:ℝ)^(d*j)))/8 =
          Real.exp (-(2*K*(16:ℝ)^(d*j))-Real.log 8) by
          rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg (Real.log 8),Real.exp_log (by norm_num : (0:ℝ)<8)]
          ring]
        exact Real.exp_le_exp.mpr (by linarith)
      have hSmass' := (mul_le_mul_of_nonneg_right hγ (show 0≤(2:ℝ)^n by positivity)).trans hSmass
      apply hSmass'.trans
      apply Nat.cast_le.mpr
      apply card_le_card
      intro w hw
      simp only [Finset.mem_filter,mem_univ,true_and] at hw ⊢
      exact fun T hT=>(hw T hT).trans hwidth
    let R := Sᶜ
    let k := R.card
    have hsum : S.card+k=n := by dsimp [k,R]; simpa using S.card_add_card_compl
    have hk3 : (k:ℝ)≤(3/4:ℝ)*n := by
      have h : n<4*S.card := by omega
      have h' : (n:ℝ)≤4*(S.card:ℝ) := by exact_mod_cast h.le
      have hs : (S.card:ℝ)+(k:ℝ)=n := by exact_mod_cast hsum
      linarith
    have hkn : k<n := by
      exact_mod_cast (show (k:ℝ)<n by linarith)
    let z' := z*(k:ℝ)/n
    have hz'0 : 0≤z' := by dsimp [z']; positivity
    have hz'3 : z'≤(3/4)*z := by
      dsimp [z']
      apply (div_le_iff₀ hnR).mpr
      have h := mul_le_mul_of_nonneg_left hk3 hz0.le
      nlinarith
    let BR := B*W*ρ
    have hBR : 0≤BR := by positivity
    have hres : Real.exp (-C*z'-Real.log 2)≤fairProb (goodRestricted F R BR) := by
      by_cases hk:k=0
      · have hr : R=∅ := card_eq_zero.mp hk
        have H : ∀ w:↥R→Bool, goodRestricted F R BR w := by
          intro w T hT
          have h0 : IsEmpty ↥R := by rw [hr]; infer_instance
          letI := h0
          simpa using hBR
        have h1 : fairProb (goodRestricted F R BR)=1 := by
          apply le_antisymm
          · rw [←fair_prob_true (I:=↥R)]
            exact fair_prob_mono (fun _ _=>True.intro)
          · rw [←fair_prob_true (I:=↥R)]
            exact fair_prob_mono (fun w _=>H w)
        rw [h1]
        exact Real.exp_le_one_iff.mpr (by
          have hlog := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
          nlinarith [mul_nonneg hC.le hz'0])
      · have hk0 : 0<k := Nat.pos_of_ne_zero hk
        have hkR : (0:ℝ)<k := by exact_mod_cast hk0
        have hz' : 0<z' := by dsimp [z']; positivity
        let e : Fin k≃↥R := (Fintype.equivFinOfCardEq (by simp [k])).symm
        let P' (i:Fin k):=P (e i).val
        have hsize' : Q*z'≤k := by
          change Q*(z*(k:ℝ)/n)≤(k:ℝ)
          rw [←mul_div_assoc,←mul_assoc]
          exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (n:ℝ) (k:ℝ)] using mul_le_mul_of_nonneg_right hsize hkR.le)
        have hratio : (k:ℝ)/n≤3/4 := (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hk3)
        have hscale := residual_scale_identity d (by omega) (n:ℝ) (k:ℝ) z hnR hkR hz0
        have hscaled : Real.sqrt (k:ℝ)/z'^beta d ≤ W*ρ := by
          change Real.sqrt (k:ℝ)/(z*(k:ℝ)/n)^beta d≤_
          rw [hscale]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hα.le) hW.le
        by_cases hlarge:1≤z'
        · have H := ih k hkn P' z' hlarge hsize'
          have hmono : fairProb (goodTrace (halfspaceFamily P') (B*Real.sqrt k/z'^beta d))≤
              fairProb (goodTrace (halfspaceFamily P') BR) := by
            apply fair_prob_mono
            intro w hw T hT
            have hh := mul_le_mul_of_nonneg_left hscaled hB.le
            exact (hw T hT).trans (by dsimp [BR]; convert hh using 1 <;> ring)
          apply le_trans _ (H.trans (hmono.trans (restricted_trace_prob_lower P R e BR)))
          exact Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)])
        · have H := HB k P'
          have hsq : Real.sqrt (k:ℝ)≤Real.sqrt (k:ℝ)/z'^beta d := by
            have hpow : z'^beta d≤1 := Real.rpow_le_one hz'.le (le_of_not_ge hlarge)
              (beta_positive d (by omega)).le
            have hp : 0<z'^beta d := Real.rpow_pos_of_pos hz' _
            apply (le_div_iff₀ hp).mpr
            simpa using mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
          have hB0scale : B0*Real.sqrt (k:ℝ)≤BR := by
            calc
              _ ≤ B*Real.sqrt (k:ℝ) := mul_le_mul_of_nonneg_right hbb (by positivity)
              _ ≤ B*(Real.sqrt (k:ℝ)/z'^beta d) := mul_le_mul_of_nonneg_left hsq hB.le
              _ ≤ B*(W*ρ) := mul_le_mul_of_nonneg_left hscaled hB.le
              _ = _ := by dsimp [BR]; ring
          have hmono : fairProb (goodTrace (halfspaceFamily P') (B0*Real.sqrt k))≤
              fairProb (goodTrace (halfspaceFamily P') BR) :=
            fair_prob_mono (fun w hw T hT=>(hw T hT).trans hB0scale)
          apply le_trans _ (H.trans (hmono.trans (restricted_trace_prob_lower P R e BR)))
          rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC.le hz'0])
    have hcomb := combine_restricted_good F S (16*W) BR
    change fairProb (goodRestricted F S (16*W))*fairProb (goodRestricted F R BR)≤
      fairProb (goodTrace F (16*W+BR)) at hcomb
    have hprob := mul_le_mul hmassS hres (Real.exp_pos _).le
      (show 0≤fairProb (goodRestricted F S (16*W)) from (Real.exp_pos _).le.trans hmassS)
    have hprob2 : Real.exp (-C*z)≤Real.exp (-a*z)*Real.exp (-C*z'-Real.log 2) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [C]
      have h1 := mul_le_mul_of_nonneg_left hz'3 hC.le
      have h2 := mul_le_mul_of_nonneg_left hz (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      dsimp [C] at h1
      nlinarith
    apply (hprob2.trans (hprob.trans hcomb)).trans
    apply fair_prob_mono
    intro w hw T hT
    apply (hw T hT).trans
    dsimp [BR]
    have h := mul_le_mul_of_nonneg_right hreserve hW.le
    dsimp [W] at h
    convert h using 1 <;> ring

end
end Vale.CompanionSmall
