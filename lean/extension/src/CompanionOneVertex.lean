import CompanionRateRound
import CompanionBinomialInterval
import CompanionTargets

/-! Exact one-vertex and simplex lower bounds for the growing-tolerance
companion theorem; the score/VC upper bound is a separate direction. -/
namespace Vale.CompanionLarge
open Finset
open scoped BigOperators

private theorem quotient_bounds {n h : ℕ} (hh : 0 < h) :
    ((n/h:ℕ):ℝ) ≤ (n:ℝ)/(h:ℝ) ∧ (n:ℝ)/(h:ℝ) < ((n/h:ℕ):ℝ)+1 := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  constructor
  · rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self n h
  · rw [div_lt_iff₀ hp]
    have a : ((n/h:ℕ):ℝ)*(h:ℝ)+(n%h:ℕ) = n := by exact_mod_cast (by simpa [mul_comm] using Nat.div_add_mod n h : n/h*h+n%h=n)
    have b : ((n%h:ℕ):ℝ) < h := by exact_mod_cast Nat.mod_lt n hh
    nlinarith only [a,b]

/-- Exact site rate estimate for a balanced obstruction (using one extra
trial at the maximal site, if a divides n).  Uniform in n,r,t. -/
theorem balanced_site_rate {h n r t : ℕ} (hh : 0 < h) (hn : 0 < n)
    (hr : 2 ≤ r) (ht : (t:ℝ) ≤ Vale.Companion.mean n r)
    (hJ : 0 ≤ Vale.Companion.rate n r t) :
    realRate ((n/h+1:ℕ):ℝ) ((t/h:ℕ):ℝ) (1/(r:ℝ)) ≤
      Vale.Companion.rate n r t/(h:ℝ) + Real.log (2+Vale.Companion.rate n r t) + 10 := by
  let V : ℝ := (n:ℝ)/h
  let N : ℝ := (n/h+1:ℕ)
  let x : ℝ := (t:ℝ)/h
  let k : ℝ := (t/h:ℕ)
  let p : ℝ := 1/(r:ℝ)
  let J := Vale.Companion.rate n r t
  have nhp : 0 < (h:ℝ) := by exact_mod_cast hh
  have nnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have Vp : 0 < V := div_pos nnp nhp
  have Vlt : V < N := by
    dsimp [V,N]; push_cast
    exact (quotient_bounds (n:=n) hh).2
  have Np : 0 < N := Vp.trans Vlt
  have Nle : N ≤ V+1 := by
    dsimp [N,V]; push_cast
    linarith [(quotient_bounds (n:=n) hh).1]
  have xp : 0 ≤ x := by positivity
  have kpos : 0 ≤ k := by positivity
  have kx : k ≤ x := (quotient_bounds (n:=t) hh).1
  have kround : x-k ≤ 1 := by linarith [(quotient_bounds (n:=t) hh).2]
  have pp : 0 < p := one_div_pos.2 rp
  have p2 : p ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
  have p1 : p < 1 := by linarith
  have xmean : x ≤ V*p := by
    dsimp [x,V,p]
    rw [show (n:ℝ)/h*(1/(r:ℝ)) = ((n:ℝ)/r)/h by ring]
    exact div_le_div_of_nonneg_right ht nhp.le
  have xV : x < V := by
    have := mul_le_mul_of_nonneg_left p2 Vp.le
    linarith
  have xN : x ≤ N*p := xmean.trans (mul_le_mul_of_nonneg_right Vlt.le pp.le)
  have JV : realRate V x p = J/(h:ℝ) := by
    dsimp [V,x,p,J]
    rw [rate_scale nhp nnp,realRate,Vale.CompanionLarge.rate_bernoulliKL hn hr]
  have E := rate_extend Vp Vlt xp xV pp p1
  rw [JV] at E
  have L : Real.log (1/(1-p)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (sub_pos.2 p1))
    have h2 : 1/(1-p) ≤ 2 := (div_le_iff₀ (sub_pos.2 p1)).mpr (by linarith)
    linarith
  have En : realRate N x p ≤ J/(h:ℝ)+1 := by
    have H := mul_le_mul_of_nonneg_left L (sub_nonneg.2 Vlt.le)
    linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have EnJ : realRate N x p ≤ J+1 := by
    linarith [(div_le_self hJ h1)]
  have Qlog : 0 ≤ Real.log (2+J) := Real.log_nonneg (by linarith)
  change realRate N k p ≤ J/(h:ℝ)+Real.log (2+J)+10
  rcases xp.eq_or_lt with xz | xp
  · have kz : k=x := by linarith
    rw [kz]
    linarith
  · have R1 := rate_round_loss Np xp kpos kx kround xN pp p2
    have R2 := rounding_log_bound Np xp (sub_nonneg.2 kx) kround
      (by linarith : x-k≤x) pp p2 xN hJ EnJ
    linarith only [R1,R2,En]

/-- Uniform lower binomial tail extended to k=0, with a single constant
0<c≤1. -/
theorem bin_mass_lower_tail_zero :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ N k : ℕ, 0 < N → ∀ p : ℝ, 0 < p → (k:ℝ)/N ≤ p → p ≤ 1/2 →
        let B := (N:ℝ)*bernoulliKL ((k:ℝ)/N) p
        c/Real.sqrt (1+B) * Real.exp (-B) ≤
          ∑ z ∈ Iic k, binMass N z p := by
  obtain ⟨c,cp,C⟩ := bin_mass_lower_tail
  refine ⟨min c 1,lt_min cp zero_lt_one,min_le_right _ _,?_⟩
  intro N k hN p pp hkp p2
  have p1 : p < 1 := by linarith
  let q := (k:ℝ)/N
  let B := (N:ℝ)*bernoulliKL q p
  change min c 1/Real.sqrt (1+B)*Real.exp (-B) ≤ _
  by_cases hk : 0 < k
  · have qp : 0 < q := by positivity
    have Bn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _)
      ((mul_nonneg pp.le (sq_nonneg _)).trans (kl_ge_sqrt qp hkp p1))
    have b := C N k hk hN p hkp p2
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _)
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans b
  · have kz : k=0 := by omega
    subst k
    have Bz : B = -(N:ℝ)*Real.log (1-p) := by
      dsimp [B,q,bernoulliKL]
      simp [←inv_eq_one_div,Real.log_inv] <;> ring
    have Bn : 0 ≤ B := by
      rw [Bz]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))
        (Real.log_nonpos (sub_pos.2 p1).le (by linarith))
    have exact0 : binMass N 0 p = Real.exp (-B) := by
      rw [Bz,neg_mul,neg_neg,Real.exp_nat_mul,Real.exp_log (sub_pos.2 p1)]
      simp [binMass]
    have eq : (Iic 0 : Finset ℕ) = {0} := by ext j; simp
    rw [eq,sum_singleton]
    rw [exact0]
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).mpr
    have sq : (1:ℝ) ≤ Real.sqrt (1+B) := by simpa using Real.sqrt_le_sqrt (show 1≤1+B by linarith)
    linarith [min_le_right c (1:ℝ)]

/-- One Vertex lemma in the paper, with N=floor(n/h)+1 (therefore
also valid for the paper's N=ceil(n/h) by monotonicity).
Absolute constant and Q^{-2} loss, no n/r bound. -/
theorem one_vertex_growing_t :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ h n r t : ℕ, 0 < h → 0 < n → 2 ≤ r →
        (t:ℝ) ≤ Vale.Companion.mean n r → 0 ≤ Vale.Companion.rate n r t →
        ∀ a : Fin r,
        c/(Vale.Companion.Q n r t)^2 * Real.exp (-Vale.Companion.rate n r t/(h:ℝ)) ≤
          Vale.WindowLower.marginalLow (n/h+1) (t/h) a := by
  obtain ⟨c,cp,c1,C⟩ := bin_mass_lower_tail_zero
  refine ⟨c*Real.exp (-10)/15,by positivity,?_,?_⟩
  · have h := Real.exp_le_one_iff.mpr (by norm_num : (-10:ℝ)≤0)
    have C1 := mul_le_mul_of_nonneg_left h cp.le
    linarith
  intro h n r t hh hn hr ht hJ a
  let N : ℕ := n/h+1
  let k : ℕ := t/h
  let p : ℝ := 1/(r:ℝ)
  let B := realRate (N:ℝ) (k:ℝ) p
  let J := Vale.Companion.rate n r t
  let Q := 2+J
  have Qp : 0 < Q := by dsimp [Q,J]; linarith
  have Q2 : 2 ≤ Q := by dsimp [Q,J]; linarith
  have Np : 0 < (N:ℝ) := by positivity
  have pp : 0 < p := by positivity
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p2 : p ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ)<r)).mpr (by linarith)
  have hp1 : p < 1 := by linarith
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have kmean : (k:ℝ)/N ≤ p := by
    have b := (quotient_bounds (n:=t) hh).1
    have Vlt := (quotient_bounds (n:=n) hh).2
    have HT : ((t:ℝ)/h) ≤ ((n:ℝ)/h)*p := by
      dsimp [Vale.Companion.mean] at ht
      dsimp [p]
      rw [show (n:ℝ)/h*(1/(r:ℝ))=((n:ℝ)/r)/h by ring]
      exact div_le_div_of_nonneg_right ht hp.le
    have Vlt' : (n:ℝ)/(h:ℝ) < N := by dsimp [N]; push_cast; exact Vlt
    apply (div_le_iff₀ Np).mpr
    have H := mul_le_mul_of_nonneg_right Vlt'.le pp.le
    dsimp [k]
    linarith only [HT,H,b]
  have hkN : k ≤ N := by
    have H := (div_le_iff₀ Np).mp kmean
    have H2 := mul_le_mul_of_nonneg_right p2 Np.le
    have K : (k:ℝ) ≤ N := by linarith
    exact_mod_cast K
  have Bt : B ≤ J/(h:ℝ)+Real.log Q+10 := balanced_site_rate hh hn hr ht hJ
  have Bn : 0 ≤ B := by
    by_cases hk0 : k=0
    · dsimp [B,realRate,bernoulliKL]
      simp [hk0]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos
        (sub_pos.2 hp1).le (by linarith))
    · have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact mul_nonneg Np.le
        ((mul_nonneg pp.le (sq_nonneg _)).trans (kl_ge_sqrt (div_pos kp Np) kmean hp1))
  have Bs : Real.sqrt (1+B) ≤ 15*Q := by
    have jh := div_le_self hJ hh1
    have lQ := Real.log_le_sub_one_of_pos Qp
    have K : 1+B ≤ 15*Q := by dsimp [Q,J] at *; linarith
    have S : Real.sqrt (1+B) ≤ 1+B := by
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 1+B)
      nlinarith [Real.sqrt_nonneg (1+B),mul_nonneg (show 0≤B from Bn) (show 0≤1+B by linarith)]
    exact S.trans K
  have Bexp : Real.exp (-10)/Q * Real.exp (-J/(h:ℝ)) ≤ Real.exp (-B) := by
    calc
      _ = Real.exp (-10) * Real.exp (-Real.log Q) * Real.exp (-J/(h:ℝ)) := by
        rw [Real.exp_neg (Real.log Q),Real.exp_log Qp,div_eq_mul_inv]
      _ = Real.exp (-10-Real.log Q-J/(h:ℝ)) := by
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have L := C N k (by positivity) p pp kmean p2
  change c/Real.sqrt (1+B)*Real.exp (-B) ≤ _ at L
  rw [← marginalLow_eq_binMass_sum hr hkN a] at L
  have norm : c*Real.exp (-10)/15/Q^2*Real.exp (-J/(h:ℝ)) =
      (c/(15*Q))*(Real.exp (-10)/Q*Real.exp (-J/(h:ℝ))) := by
    ring
  change c*Real.exp (-10)/15/Q^2*Real.exp (-J/(h:ℝ)) ≤ _
  rw [norm]
  refine (mul_le_mul ?_ Bexp (by positivity) (by positivity)).trans L
  exact div_le_div_of_nonneg_left cp.le (Real.sqrt_pos.2 (by linarith)) Bs

end Vale.CompanionLarge
