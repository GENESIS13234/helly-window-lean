import FairProbability
import CompanionSplitNoise
import SharpGrowth
namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionLarge Vale.CompanionBiased Vale.CompanionPacking
open scoped Classical
noncomputable section

def biasedProb {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) (G:(I→Bool)→Prop) : ℝ :=
  ∑ w:I→Bool, if G w then iid p w else 0

def goodBiasedTrace {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset (Finset I)) (p B:ℝ) (w:I→Bool) : Prop :=
  ∀ T∈F, |∑ i∈T,zcoin p (w i)|≤B

theorem biased_prob_mono {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) (hp:0≤p) (hp1:p≤1)
    {G H:(I→Bool)→Prop} (h:∀ w,G w→H w) : biasedProb p G≤biasedProb p H := by
  apply sum_le_sum
  intro w _
  by_cases hg:G w
  · simp [hg,h w hg]
  · by_cases hh:H w
    · simp [hg,hh,iid,coin]
      exact prod_nonneg (fun i _ => by split <;> linarith)
    · simp [hg,hh]

theorem iid_half_constant {I:Type*} [Fintype I] (w:I→Bool) :
    iid (1/2) w = (2:ℝ)^(-(Fintype.card I:ℝ)) := by
  unfold iid coin
  have he (i:I) : (if w i then (1/2:ℝ) else 1-1/2)=1/2 := by cases w i <;> norm_num
  simp_rw [he]
  rw [prod_const,card_univ,Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]

theorem fair_eq_biased_half {I:Type*} [Fintype I] [DecidableEq I] (G:(I→Bool)→Prop) :
    fairProb G=biasedProb (1/2) G := by
  rw [fair_prob_sum]
  unfold biasedProb
  simp_rw [iid_half_constant]
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases h:G w <;> simp [h]

/-- Base step for arbitrary rational Bernoulli p: probability at least
one half of simultaneous error O_d(sqrt n), with no K-dependent term.
Uses the previously verified actual finite concentration machinery. -/
theorem biased_trace_base (d:ℕ) (hd:2≤d) :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ, ∀ P:Fin n→Vale.Companion.Point d,
      ∀ l:ℕ,0<l → ∀ q:ℕ,q≤l →
        (1/2:ℝ)≤biasedProb ((q:ℝ)/l)
          (goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l) (C*Real.sqrt n)) := by
  classical
  obtain ⟨A,hA,H⟩ := uniform_split_from_growth (2*((d:ℝ)+1)) d (by omega) (by positivity)
  refine ⟨4*A,by positivity,?_⟩
  intro n P l hl q hq
  by_cases hn:n=0
  · subst n
    have hall (w:Fin 0→Bool) : goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l) (4*A*Real.sqrt 0) w := by
      intro T _
      have he : T=∅ := Finset.eq_empty_of_isEmpty _
      simp [he]
    have eq : biasedProb ((q:ℝ)/l) (goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l) (4*A*Real.sqrt (0:ℕ))) = 1 := by
      unfold biasedProb
      rw [←iid_total ((q:ℝ)/l) (D:=Fin 0)]
      apply sum_congr rfl
      intro w _
      split
      · rfl
      · rename_i h
        exact (h (by simpa only [Nat.cast_zero] using hall w)).elim
    rw [eq]
    norm_num
  · have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hlR : 0<(l:ℝ) := by exact_mod_cast hl
    let m := 2*(n:ℝ)/l
    have hm:0<m := by dsimp [m]; positivity
    have hG : PolynomialGrowth (halfspaceFamily P) (2*((d:ℝ)+1)) d := by
      simpa only [Vale.Companion.Point,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using halfspace_sharp_growth P
    have h1 : m*(l:ℝ)/2≤((univ:Finset (Fin n)).card:ℝ) := by
      simp [m, card_univ,Fintype.card_fin,div_mul_cancel₀ _ hlR.ne']
    have h2 : ((univ:Finset (Fin n)).card:ℝ)≤2*m*(l:ℝ) := by
      rw [card_univ,Fintype.card_fin]
      dsimp [m]; field_simp; linarith
    have noise := H (halfspaceFamily P) hG m hm 1 (by omega) l (by omega) univ h1 h2 q hq
    simp only [inter_univ] at noise
    have hEq : 2*(A*Real.sqrt m)*Real.sqrt l ≤ 4*A*Real.sqrt n := by
      have hh : Real.sqrt m*Real.sqrt l=Real.sqrt (2*(n:ℝ)) := by
        rw [←Real.sqrt_mul hm.le]
        congr 1
        exact div_mul_cancel₀ _ hlR.ne'
      have hbound : Real.sqrt (2*(n:ℝ))≤2*Real.sqrt n := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
        have hh : Real.sqrt 2≤2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg (2:ℝ)]
        exact mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
      calc
        _ = 2*A*(Real.sqrt m*Real.sqrt l) := by ring
        _ = 2*A*Real.sqrt (2*(n:ℝ)) := by rw [hh]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbound (show 0≤2*A by positivity)]
    have noise' : (1/2:ℝ)≤biasedProb ((q:ℝ)/l) (goodBiasedTrace (halfspaceFamily P) ((q:ℝ)/l) (2*(A*Real.sqrt m)*Real.sqrt l)) := by
      convert noise using 1
      unfold biasedProb goodBiasedTrace
      congr 1
      funext w
      split <;> rfl
    apply noise'.trans
    apply biased_prob_mono ((q:ℝ)/l) (by positivity) ((div_le_one hlR).mpr (by exact_mod_cast hq))
    intro w hw T hT
    exact (hw T hT).trans hEq

theorem fair_trace_base (d:ℕ) (hd:2≤d) :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ, ∀ P:Fin n→Vale.Companion.Point d,
      (1/2:ℝ)≤fairProb (goodTrace (halfspaceFamily P) (C*Real.sqrt n)) := by
  obtain ⟨C,hC,H⟩ := biased_trace_base d hd
  refine ⟨2*C,by positivity,?_⟩
  intro n P
  rw [fair_eq_biased_half]
  have hh : (1/2:ℝ)≤biasedProb (1/2) (goodBiasedTrace (halfspaceFamily P) (1/2) (C*Real.sqrt n)) := by simpa only [Nat.cast_one,Nat.cast_ofNat] using H n P 2 (by omega) 1 (by omega)
  apply hh.trans
  apply biased_prob_mono (1/2) (by norm_num) (by norm_num)
  intro w hw T hT
  have eq : ∑ i∈T,signValue (w i) = 2*(∑ i∈T,zcoin (1/2) (w i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    cases h:w i <;> norm_num [signValue,zcoin,h]
  rw [eq,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  linarith [hw T hT]

end
end Vale.CompanionSmall
