import CompanionConcentration
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators
/-- Actual chaining with polynomial trace growth. Uses radii 16^(-j)
rather than dyadic radii: the stronger shrink permits geometric error
thresholds and avoids an asymptotic series argument. -/
theorem polynomial_trace_chaining_near {n b : ℕ} (hn : 0 < n) (bp : 0 < b)
    (F : Finset (Finset (Fin n))) (C δ u : ℝ) (v : ℕ)
    (hv : 0 < v) (hC : 0 ≤ C) (hd : 0 < δ) (hd1 : δ ≤ 1) (hu : 0 ≤ u)
    (growth : PolynomialGrowth F C v) (c : Fin b) :
    let K := max 1 ((C*((4*(v:ℝ)+3)/δ)^v)^2)
    let q := 2*(v:ℝ)*Real.log 16
    let B := u+2*Real.log K+2*q+1
    ∃ N₀ : Finset (Finset (Fin n)), N₀ ⊆ F ∧ (N₀.card:ℝ) ≤ K ∧
      ∃ bad : Finset (Fin n → Fin b), mass bad ≤ 2*Real.exp (-u) ∧
      ∀ w ∉ bad, ∀ H ∈ F, ∃ X ∈ N₀,
        ((separation H X).card:ℝ) ≤ δ*(n:ℝ) ∧
        |centeredCount H c w-centeredCount X c w| ≤
          2*Real.sqrt (4*δ*(n:ℝ)*B) := by
  classical
  let K := max 1 ((C*((4*(v:ℝ)+3)/δ)^v)^2)
  let q : ℝ := 2*(v:ℝ)*Real.log 16
  let B := u+2*Real.log K+2*q+1
  have K1 : 1 ≤ K := le_max_left _ _
  have Kp : 0 < K := by linarith
  have a0 : 0 ≤ Real.log K := Real.log_nonneg K1
  have q0 : 0 ≤ q := by unfold q; positivity
  have Bp : 0 < B := by unfold B; linarith
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let rad (j : ℕ) := δ/(16:ℝ)^j
  have radp (j : ℕ) : 0 < rad j := by unfold rad; positivity
  have rad1 (j : ℕ) : rad j ≤ 1 := by
    unfold rad
    exact (div_le_one (by positivity)).2 (hd1.trans (one_le_pow₀ (by norm_num)))
  have chooseNet (j : ℕ) := polynomial_actual_trace_net F C (rad j) v hn hv hC (radp j) (rad1 j) growth
  let net (j : ℕ) := (chooseNet j).choose
  have ns (j : ℕ) : net j ⊆ F := (chooseNet j).choose_spec.1
  have nc (j : ℕ) : (net j).card ≤ K*Real.exp ((j:ℝ)*q) := by
    calc
      _ ≤ (C*((4*(v:ℝ)+3)/rad j)^v)^2 := (chooseNet j).choose_spec.2.1
      _ = ((C*((4*(v:ℝ)+3)/δ)^v)^2)*Real.exp ((j:ℝ)*q) := by
        have eq : (4*(v:ℝ)+3)/rad j = ((4*(v:ℝ)+3)/δ)*16^j := by
          dsimp [rad]; field_simp
        have pE : (((16:ℝ)^j)^v)^2 = Real.exp ((j:ℝ)*q) := by
          calc
            _ = (((Real.exp (Real.log 16))^j)^v)^2 := by rw [Real.exp_log (by norm_num : (0:ℝ)<16)]
            _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]; congr 1; dsimp [q]; push_cast; ring
        rw [← pE,eq]
        simp only [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let d (j : ℕ) : ℝ := 2*rad j*n
  let x (j : ℕ) : ℝ := Real.sqrt (4*δ*n*B)/(2:ℝ)^j
  have dp (j : ℕ) : 0 < d j := by unfold d; positivity
  have xn (j : ℕ) : 0 ≤ x j := by unfold x; positivity
  have bounded : ∀ j : ℕ, ((net j).card:ℝ)*((net (j+1)).card:ℝ)*
      (2*Real.exp (-(x j)^2/(2*d j))) ≤
      2*Real.exp (-u)*(1/2:ℝ)^(j+1) := by
    intro j
    have e : -(x j)^2/(2*d j) = -B*(4:ℝ)^j := by
      dsimp [x,d,rad]
      rw [div_pow,Real.sq_sqrt (by positivity)]
      field_simp
      have P2 : ((2:ℝ)^j)^2=(4:ℝ)^j := by
        rw [← pow_mul,Nat.mul_comm j 2,pow_mul]; norm_num
      have P4 : (16:ℝ)^j=(4:ℝ)^j*(4:ℝ)^j := by rw [← mul_pow]; norm_num
      rw [P2,P4]
      ring
    have j4 : (j:ℝ)+1 ≤ 4^j := by
      exact_mod_cast (show j+1 ≤ 4^j from (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_left (by norm_num) _))
    have ex : 2*Real.log K+((j:ℝ)+(j+1))*q-B*(4:ℝ)^j ≤ -u-((j:ℝ)+1) := by
      have H := mul_le_mul_of_nonneg_right j4 Bp.le
      dsimp [B] at H
      nlinarith only [H,mul_nonneg (Nat.cast_nonneg j) hu,mul_nonneg (Nat.cast_nonneg j) a0,q0]
    calc
      _ ≤ (K*Real.exp ((j:ℝ)*q))*(K*Real.exp (((j+1:ℕ):ℝ)*q))*
          (2*Real.exp (-(x j)^2/(2*d j))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (nc j) (nc (j+1)) (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 2*Real.exp (2*Real.log K+((j:ℝ)+(j+1))*q-B*(4:ℝ)^j) := by
        rw [e,show K=Real.exp (Real.log K) from (Real.exp_log Kp).symm] 
        push_cast
        rw [show (Real.exp (Real.log K)*Real.exp ((j:ℝ)*q))*
          (Real.exp (Real.log K)*Real.exp (((j:ℝ)+1)*q))*(2*Real.exp (-B*4^j)) =
          2*(Real.exp (Real.log K)*Real.exp ((j:ℝ)*q)*Real.exp (Real.log K)*
          Real.exp (((j:ℝ)+1)*q)*Real.exp (-B*4^j)) by ring]
        simp_rw [← Real.exp_add]
        rw [Real.log_exp]
        congr 2
        ring
      _ ≤ 2*Real.exp (-u-((j:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) (by norm_num)
      _ ≤ _ := by
        rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
        rw [show -((j:ℝ)+1) = ((j+1:ℕ):ℝ)*(-1) by push_cast; ring,Real.exp_nat_mul]
        have ee : Real.exp (-1) ≤ (1/2:ℝ) := by
          rw [Real.exp_neg]
          apply inv_le_iff_one_le_mul₀ (Real.exp_pos _) |>.2
          linarith [Real.add_one_le_exp (1:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ee _) (by positivity)) (by positivity)
  have geom (L : ℕ) : ∑ j ∈ range L,(1/2:ℝ)^j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    exact (div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1<0)).2 (by linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) L])
  let bad := chainBad net d x n c
  have badBound : mass bad ≤ 2*Real.exp (-u) := by
    apply (chainBad_mass bp net d x n c (fun j _ => dp j) (fun j _ => xn j)).trans
    apply (sum_le_sum (fun j _ => bounded j)).trans
    rw [← mul_sum]
    have hs : ∑ j ∈ range n,(1/2:ℝ)^(j+1) ≤ 1 := by
      simp_rw [pow_succ]
      rw [← sum_mul]
      linarith [geom n]
    simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.exp (-u) by positivity)
  refine ⟨net 0,ns 0,by change ((net 0).card:ℝ) ≤ K; have H:=nc 0; simpa only [Nat.cast_zero,zero_mul,Real.exp_zero,mul_one] using H,bad,badBound,?_⟩
  intro w hw H hH
  let path (j : ℕ) := ((chooseNet j).choose_spec.2.2 H hH).choose
  have pm (j : ℕ) : path j ∈ net j := ((chooseNet j).choose_spec.2.2 H hH).choose_spec.1
  have pr (j : ℕ) : ((separation H (path j)).card:ℝ) ≤ rad j*n :=
    ((chooseNet j).choose_spec.2.2 H hH).choose_spec.2
  have pair (j : ℕ) (hj : j<n) : ((separation (path j) (path (j+1))).card:ℝ) ≤ d j := by
    have tr := (Nat.cast_le (α := ℝ)).mpr (separation_triangle (path j) H (path (j+1)))
    rw [Nat.cast_add,separation_comm (path j) H] at tr
    have mono : rad (j+1) ≤ rad j := by
      dsimp [rad]
      apply div_le_div_of_nonneg_left hd.le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have H1 := pr j
    have H2 := (pr (j+1)).trans (mul_le_mul_of_nonneg_right mono np.le)
    unfold d
    linarith
  have last : H=path n := by
    apply representative_exact H (path n) (rad n) (pr n)
    dsimp [rad]
    have hn16 : (n:ℝ) < 16^n := by
      exact_mod_cast (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) n))
    have H := mul_le_mul_of_nonneg_right hd1 np.le
    rw [one_mul] at H
    rw [div_mul_eq_mul_div]
    exact (div_lt_one (by positivity)).2 (H.trans_lt hn16)
  have chain := chaining_path_bound net d x n c w hw path (fun j _ => pm j) pair
  rw [← last] at chain
  refine ⟨path 0,pm 0,by simpa [rad] using pr 0,chain.trans ?_⟩
  unfold x
  simp only [div_eq_mul_inv,← inv_pow,← mul_sum]
  have hg := geom n
  have hinv : (2:ℝ)⁻¹ = 1/2 := by norm_num
  rw [hinv]
  change Real.sqrt (4*δ*n*B)*(∑ j ∈ range n,(1/2:ℝ)^j) ≤ 2*Real.sqrt (4*δ*n*B)
  linarith only [mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (4*δ*n*B))]

end Vale.CompanionUpper
