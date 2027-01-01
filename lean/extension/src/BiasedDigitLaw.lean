import TraceBaseMass
namespace Vale.CompanionSmall
open Finset Vale.WindowLog
open scoped Classical
noncomputable section

def mixLetter (c:Bool) (xy:Bool×Bool) : Bool := if xy.1 then xy.2 else c
def mixWord {n:ℕ} (c:Bool) (mask y:Fin n→Bool) (i:Fin n) : Bool :=
  mixLetter c (mask i,y i)
def fixedBit (c:Bool) : ℝ := if c then 1 else 0

/-- One finite binary-digit decomposition of an arbitrary Bernoulli
parameter (p+c)/2 into a fair active mask and independent residual
Bernoulli p.  This is exact, not an approximation by dyadic probabilities. -/
theorem biased_digit_law {n:ℕ} (c:Bool) (p:ℝ) (G:(Fin n→Bool)→Prop) :
    biasedProb ((p+fixedBit c)/2) G =
      fairAvg (fun mask=>biasedProb p (fun y=>G (mixWord c mask y))) := by
  classical
  let q := (p+fixedBit c)/2
  let f := mixLetter c
  let mu (v:Bool×Bool) : ℝ := (1/2)*coin p v.2
  let g (w:Fin n→Bool) : ℝ := if G w then 1 else 0
  have hletter (x:Bool) : (∑ v:Bool×Bool,if f v=x then mu v else 0)=coin q x := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    cases c <;> cases x <;> simp [f,mu,q,coin,mixLetter,fixedBit] <;> ring
  have hs := word_map (D:=Fin n) f mu (coin q) hletter g
  let e : ((Fin n→Bool)×(Fin n→Bool))≃(Fin n→Bool×Bool) :=
    { toFun z:=fun i=>(z.1 i,z.2 i)
      invFun z:=(fun i=>(z i).1,fun i=>(z i).2)
      left_inv z:=rfl
      right_inv z:=by funext i; exact Prod.eta _ }
  have left : (∑ x:Fin n→Bool×Bool, (∏ j,mu (x j))*g (f∘x)) =
    ∑ mask:Fin n→Bool,∑ y:Fin n→Bool,
      ((1/2:ℝ)^n*iid p y)*g (mixWord c mask y) := by
    rw [←e.sum_comp (fun x:Fin n→Bool×Bool=>(∏ j,mu (x j))*g (f∘x)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro mask _
    apply sum_congr rfl
    intro y _
    unfold mu
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [left] at hs
  have right : (∑ w:Fin n→Bool,(∏ j,coin q (w j))*g w)=biasedProb q G := by
    unfold biasedProb iid g
    apply sum_congr rfl
    intro w _
    by_cases h:G w <;> simp [h]
  rw [right] at hs
  change biasedProb q G=_
  rw [←hs]
  unfold fairAvg biasedProb g
  rw [one_div,inv_pow]
  simp_rw [div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro mask _
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  by_cases h:G (mixWord c mask y) <;> simp [h,mul_assoc,mul_comm,mul_left_comm]

/-- Centered count after one digit: the fixed-bit shift is an affine
coefficient of the fair mask discrepancy, and the residual contributes
only on the actual pending labels. -/
theorem digit_trace_identity {n:ℕ} (c:Bool) (p:ℝ) (T:Finset (Fin n))
    (mask y:Fin n→Bool) :
    ∑ i∈T,zcoin ((p+fixedBit c)/2) (mixWord c mask y i) =
      (p-fixedBit c)*(∑ i∈T,signValue (mask i))/2+
      ∑ i∈T∩maskSupport mask,zcoin p (y i) := by
  classical
  have H (i:Fin n) : zcoin ((p+fixedBit c)/2) (mixWord c mask y i) =
      ((p-fixedBit c)/2)*signValue (mask i) +
      if i∈maskSupport mask then zcoin p (y i) else 0 := by
    cases c <;> cases hm:mask i <;> cases hy:y i <;>
      simp [zcoin,mixWord,mixLetter,fixedBit,maskSupport,signValue,hm,hy] <;> ring
  simp_rw [H]
  rw [sum_add_distrib,←mul_sum,←sum_filter]
  have hi : T.filter (fun i=>i∈maskSupport mask)=T∩maskSupport mask := by ext i; simp
  rw [hi]
  ring

/-- Numerical consequence of one exact binary digit shift. -/
theorem digit_trace_bound {n:ℕ} (c:Bool) (p:ℝ) (hp:0≤p) (hp1:p≤1)
    (T:Finset (Fin n)) (mask y:Fin n→Bool) (A B:ℝ)
    (HA:|∑ i∈T,signValue (mask i)|≤A)
    (HB:|∑ i∈T∩maskSupport mask,zcoin p (y i)|≤B) :
    |∑ i∈T,zcoin ((p+fixedBit c)/2) (mixWord c mask y i)|≤A/2+B := by
  rw [digit_trace_identity]
  have hcoef : |p-fixedBit c|≤1 := by rw [abs_le]; cases c <;> simp [fixedBit] <;> constructor <;> linarith
  have h1 : |(p-fixedBit c)*(∑ i∈T,signValue (mask i))/2|≤A/2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (∑ i∈T,signValue (mask i)))
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 HB)

end
end Vale.CompanionSmall
