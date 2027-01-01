import CompanionLarge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import PackingMetric
import CompanionGroup
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge
open scoped BigOperators

/-- Elementary product MGF factorization for independent uniform finite
labels. It applies to arbitrary real observables at each coordinate. -/
theorem finite_mgf_factor {n b : ℕ} (bp : 0 < b)
    (g : Fin n → Fin b → ℝ) (s : ℝ) :
    avg (fun w : Fin n → Fin b => Real.exp (s*∑ j, g j (w j))) =
      ∏ j, ((∑ a, Real.exp (s*g j a))/(b:ℝ)) := by
  classical
  have bne : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  unfold avg
  simp_rw [mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (fun j a => Real.exp (s*g j a)),prod_div_distrib]
  simp

/-- One-coordinate MGF bound for a centred bounded variable, derived
by the chord inequality for exp. -/
theorem finite_chord_mgf {b : ℕ} (bp : 0 < b) (g : Fin b → ℝ)
    (mean0 : ∑ a, g a = 0) (bound : ∀ a, |g a| ≤ 1) (s : ℝ) :
    (∑ a, Real.exp (s*g a))/(b:ℝ) ≤ Real.cosh s := by
  classical
  have bpr : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  apply (div_le_iff₀ bpr).2
  calc
    _ ≤ ∑ a, (Real.cosh s+g a*Real.sinh s) := by
      apply sum_le_sum
      intro a _
      simpa only [mul_comm s] using Real.exp_mul_le_cosh_add_mul_sinh (bound a) s
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,mean0]
      simp [mul_comm]

/-- Finite Hoeffding MGF; cosh bound is passed explicitly pending
the optional Mathlib series import; no probabilistic premise. -/
theorem finite_subGaussian_mgf_aux {n b : ℕ} (bp : 0 < b)
    (D : Finset (Fin n)) (g : Fin n → Fin b → ℝ)
    (mean0 : ∀ j, ∑ a, g j a = 0)
    (bound : ∀ j a, |g j a| ≤ 1)
    (support : ∀ j, j ∉ D → ∀ a, g j a = 0)
    (s : ℝ) (coshBound : Real.cosh s ≤ Real.exp (s^2/2)) :
    avg (fun w : Fin n → Fin b => Real.exp (s*∑ j, g j (w j))) ≤
      Real.exp ((D.card:ℝ)*s^2/2) := by
  classical
  rw [finite_mgf_factor bp]
  have bne : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  have point (j : Fin n) :
      (∑ a, Real.exp (s*g j a))/(b:ℝ) ≤ if j ∈ D then Real.exp (s^2/2) else 1 := by
    by_cases hj : j ∈ D
    · simpa [hj] using (finite_chord_mgf bp (g j) (mean0 j) (bound j) s).trans coshBound
    · simp [hj,support j hj,bne]
  calc
    _ ≤ ∏ j : Fin n, if j ∈ D then Real.exp (s^2/2) else 1 := by
      apply prod_le_prod₀
      · intro j _; positivity
      · intro j _; exact point j
    _ = _ := by
      rw [prod_ite_mem,univ_inter,prod_const,← Real.exp_nat_mul]
      congr 1
      ring

open Classical in
/-- One-sided normalized finite Chernoff bound by an exponential MGF. -/
theorem finite_chernoff {n b : ℕ} (g : (Fin n → Fin b) → ℝ) {s x L : ℝ}
    (hs : 0 ≤ s) (mgf : avg (fun w => Real.exp (s*g w)) ≤ Real.exp L) :
    avg (fun w => if x ≤ g w then (1:ℝ) else 0) ≤ Real.exp (L-s*x) := by
  have point (w : Fin n → Fin b) :
      (if x ≤ g w then (1:ℝ) else 0) ≤ Real.exp (-s*x)*Real.exp (s*g w) := by
    rw [← Real.exp_add]
    split_ifs with hx
    · rw [← Real.exp_zero,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hx hs]
    · positivity
  calc
    _ ≤ avg (fun w => Real.exp (-s*x)*Real.exp (s*g w)) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun w _ => point w)) (by positivity)
    _ = Real.exp (-s*x)*avg (fun w => Real.exp (s*g w)) := by unfold avg; rw [← mul_sum,mul_div_assoc]
    _ ≤ Real.exp (-s*x)*Real.exp L := mul_le_mul_of_nonneg_left mgf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

open Classical in
/-- Two-sided Hoeffding for independent finite labels, with support size
rather than total sample size. The cosh inequality is the proved Mathlib
series result, not a hypothesis. -/
theorem finite_hoeffding {n b : ℕ} (bp : 0 < b)
    (D : Finset (Fin n)) (dpos : 0 < D.card)
    (g : Fin n → Fin b → ℝ)
    (mean0 : ∀ j, ∑ a, g j a = 0)
    (bound : ∀ j a, |g j a| ≤ 1)
    (support : ∀ j, j ∉ D → ∀ a, g j a = 0)
    (x : ℝ) (hx : 0 ≤ x) :
    avg (fun w : Fin n → Fin b => if x ≤ |∑ j,g j (w j)| then (1:ℝ) else 0) ≤
       2*Real.exp (-x^2/(2*(D.card:ℝ))) := by
  let d : ℝ := D.card
  have dp : 0 < d := Nat.cast_pos.mpr dpos
  let s := x/d
  have sn : 0 ≤ s := div_nonneg hx dp.le
  have P := finite_chernoff (x := x) (fun w : Fin n → Fin b => ∑ j,g j (w j)) sn
    (finite_subGaussian_mgf_aux bp D g mean0 bound support s (Real.cosh_le_exp_half_sq s))
  have N := finite_chernoff (x := x) (fun w : Fin n → Fin b => ∑ j,-g j (w j)) sn
    (finite_subGaussian_mgf_aux bp D (fun j a => -g j a)
      (fun j => by simp [mean0 j]) (fun j a => by simpa using bound j a)
      (fun j hj a => by simp [support j hj a]) s (Real.cosh_le_exp_half_sq s))
  have expo : d*s^2/2-s*x = -x^2/(2*d) := by dsimp [s]; field_simp; ring
  change avg _ ≤ Real.exp (d*s^2/2-s*x) at P N
  rw [expo] at P N
  have pt (w : Fin n → Fin b) :
      (if x ≤ |∑ j,g j (w j)| then (1:ℝ) else 0) ≤
        (if x ≤ ∑ j,g j (w j) then 1 else 0)+(if x ≤ ∑ j,-g j (w j) then 1 else 0) := by
    simp only [sum_neg_distrib]
    simp only [le_abs]
    by_cases h1 : x ≤ ∑ j,g j (w j) <;> by_cases h2 : x ≤ -∑ j,g j (w j) <;> simp [h1,h2]
  calc
    _ ≤ avg (fun w : Fin n → Fin b =>
      (if x ≤ ∑ j,g j (w j) then 1 else 0)+(if x ≤ ∑ j,-g j (w j) then 1 else 0)) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun w _ => pt w)) (by positivity)
    _ = avg (fun w : Fin n → Fin b => if x ≤ ∑ j,g j (w j) then 1 else 0)+
        avg (fun w : Fin n → Fin b => if x ≤ ∑ j,-g j (w j) then 1 else 0) := by
      simp [avg,sum_add_distrib,add_div]
    _ ≤ _ := by linarith [P,N]

/-- Centred difference of counts between two arbitrary traces. -/
noncomputable def centeredCount {n b : ℕ} (A : Finset (Fin n)) (c : Fin b)
    (w : Fin n → Fin b) : ℝ :=
  (Vale.WindowUpper.hits A c w:ℝ)-(A.card:ℝ)/b

open Classical in
theorem centered_increment_hoeffding {n b : ℕ} (bp : 0 < b) (A B : Finset (Fin n))
    (c : Fin b) (x : ℝ) (hx : 0 ≤ x)
    (dpos : 0 < (Vale.CompanionPacking.separation A B).card) :
    avg (fun w : Fin n → Fin b => if x ≤ |centeredCount A c w-centeredCount B c w| then (1:ℝ) else 0)
      ≤ 2*Real.exp (-x^2/(2*((Vale.CompanionPacking.separation A B).card:ℝ))) := by
  let D := Vale.CompanionPacking.separation A B
  let I (S : Finset (Fin n)) (j : Fin n) : ℝ := if j ∈ S then 1 else 0
  let f (a : Fin b) : ℝ := (if a=c then 1 else 0)-1/(b:ℝ)
  let g (j : Fin n) (a : Fin b) : ℝ := (I A j-I B j)*f a
  have bp' : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast bp
  have f0 : ∑ a, f a = 0 := by
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    simp [bp'.ne']
  have fbound (a : Fin b) : |f a| ≤ 1 := by
    have ib : 1/(b:ℝ) ≤ 1 := (div_le_one bp').2 b1
    have inon : 0 ≤ 1/(b:ℝ) := by positivity
    simp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have gm (j : Fin n) : ∑ a,g j a = 0 := by
    simp [g,← mul_sum,f0]
  have gb (j : Fin n) (a : Fin b) : |g j a| ≤ 1 := by
    simp only [g,I,abs_mul]
    split_ifs <;> simp [fbound a]
  have gs (j : Fin n) (hj : j ∉ D) (a : Fin b) : g j a = 0 := by
    have eq : j∈A ↔ j∈B := by
      simpa [D,Vale.CompanionPacking.separation] using hj
    simp [g,I,eq]
  have count (S : Finset (Fin n)) (w : Fin n → Fin b) :
      ∑ j,I S j * f (w j) = centeredCount S c w := by
    simp only [I,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,f,sum_sub_distrib,
      sum_const,nsmul_eq_mul,mul_one]
    have eq : (∑ j ∈ S, if w j=c then (1:ℝ) else 0) = (Vale.WindowUpper.hits S c w:ℝ) := by
      simp [Vale.WindowUpper.hits,sum_filter]
    rw [eq]
    unfold centeredCount
    ring
  have point (w : Fin n → Fin b) :
      ∑ j,g j (w j) = centeredCount A c w-centeredCount B c w := by
    simp only [g,sub_mul,sum_sub_distrib,count]
  have H := finite_hoeffding bp D dpos g gm gb gs x hx
  simpa only [point] using H

open Vale.WindowUpper
open Vale.CompanionPacking

open Classical in
/-- Strict pair deviation upper bound, including zero-distance pairs. -/
theorem increment_mass {n b : ℕ} (bp : 0 < b) (A B : Finset (Fin n))
    (c : Fin b) (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d)
    (dist : ((separation A B).card:ℝ) ≤ d) :
    mass (univ.filter (fun w : Fin n → Fin b =>
      x < |centeredCount A c w-centeredCount B c w|)) ≤
       2*Real.exp (-x^2/(2*d)) := by
  by_cases hz : (separation A B).card=0
  · have eq := (separation_zero_iff A B).mp hz
    subst B
    simp [mass,not_lt_of_ge hx]
    positivity
  · have H := centered_increment_hoeffding bp A B c x hx (Nat.pos_of_ne_zero hz)
    rw [← avg_indicator_mass]
    have mono : avg (fun w : Fin n → Fin b =>
        if w ∈ univ.filter (fun w : Fin n → Fin b =>
          x < |centeredCount A c w-centeredCount B c w|) then (1:ℝ) else 0) ≤
      avg (fun w : Fin n → Fin b =>
        if x ≤ |centeredCount A c w-centeredCount B c w| then 1 else 0) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro w _
      simp only [mem_filter,mem_univ,true_and]
      split_ifs <;> norm_num at *
      linarith
    refine mono.trans (H.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have dp : (0:ℝ)<(separation A B).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have Hdiv : x^2/(2*d) ≤ x^2/(2*((separation A B).card:ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (mul_pos (by norm_num) dp)
        (mul_le_mul_of_nonneg_left dist (by norm_num))
    simpa only [neg_div] using neg_le_neg Hdiv

noncomputable def closePairs {n : ℕ} (A B : Finset (Finset (Fin n))) (d : ℝ) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact (A ×ˢ B).filter (fun p => ((separation p.1 p.2).card:ℝ) ≤ d)

noncomputable def chainBad {n b : ℕ} (net : ℕ → Finset (Finset (Fin n)))
    (d x : ℕ → ℝ) (L : ℕ) (c : Fin b) : Finset (Fin n → Fin b) := by
  classical
  exact (range L).biUnion (fun j => (closePairs (net j) (net (j+1)) (d j)).biUnion
    (fun p => univ.filter (fun w => x j < |centeredCount p.1 c w-centeredCount p.2 c w|)))

/-- Finite chaining estimate before inserting particular scale budgets.
All probabilistic increments are the actual symbolic Hoeffding bounds.
Net-to-net events need not be independent. -/
theorem chainBad_mass {n b : ℕ} (bp : 0 < b)
    (net : ℕ → Finset (Finset (Fin n))) (d x : ℕ → ℝ) (L : ℕ) (c : Fin b)
    (hd : ∀ j<L, 0 < d j) (hx : ∀ j<L, 0 ≤ x j) :
    mass (chainBad net d x L c) ≤ ∑ j ∈ range L,
      ((net j).card:ℝ)*((net (j+1)).card:ℝ)* (2*Real.exp (-(x j)^2/(2*d j))) := by
  classical
  unfold chainBad
  apply (massBiUnion _ _).trans
  apply sum_le_sum
  intro j hj
  apply (massBiUnion _ _).trans
  let C := closePairs (net j) (net (j+1)) (d j)
  have hc : C.card ≤ (net j).card*(net (j+1)).card := by
    unfold C closePairs
    exact (card_filter_le _ _).trans_eq (card_product _ _)
  calc
    _ ≤ ∑ _p ∈ C, 2*Real.exp (-(x j)^2/(2*d j)) := by
      apply sum_le_sum
      intro p hp
      apply increment_mass bp p.1 p.2 c (x j) (d j) (hx j (mem_range.mp hj))
        (hd j (mem_range.mp hj))
      exact (mem_filter.mp hp).2
    _ = (C.card:ℝ)*(2*Real.exp (-(x j)^2/(2*d j))) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

/-- Chaining telescopes every actual trace simultaneously, provided the
last representatives are exact and selected paths obey the distances. -/
theorem chaining_path_bound {n b : ℕ}
    (net : ℕ → Finset (Finset (Fin n))) (d x : ℕ → ℝ)
    (L : ℕ) (c : Fin b) (w : Fin n → Fin b) (good : w ∉ chainBad net d x L c)
    (path : ℕ → Finset (Fin n))
    (mem : ∀ j≤L,path j ∈ net j)
    (dist : ∀ j<L,((separation (path j) (path (j+1))).card:ℝ) ≤ d j) :
    |centeredCount (path L) c w-centeredCount (path 0) c w| ≤ ∑ j ∈ range L,x j := by
  classical
  have localB (j : ℕ) (hj : j < L) :
      |centeredCount (path (j+1)) c w-centeredCount (path j) c w| ≤ x j := by
    by_contra! H
    rw [abs_sub_comm] at H
    apply good
    unfold chainBad
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr ⟨(path j,path (j+1)),?_,mem_filter.mpr ⟨mem_univ _,H⟩⟩⟩
    unfold closePairs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem j hj.le,mem (j+1) (by omega)⟩,dist j hj⟩
  have H (k : ℕ) (hk : k ≤ L) :
      |centeredCount (path k) c w-centeredCount (path 0) c w| ≤ ∑ j ∈ range k,x j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      calc
        _ = |(centeredCount (path (k+1)) c w-centeredCount (path k) c w)+
            (centeredCount (path k) c w-centeredCount (path 0) c w)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by
          linarith only [localB k (by omega),ih (by omega)]
  exact H L le_rfl

/-- Actual chaining with polynomial trace growth. Uses radii 16^(-j)
rather than dyadic radii: the stronger shrink permits geometric error
thresholds and avoids an asymptotic series argument. -/
theorem polynomial_trace_chaining {n b : ℕ} (hn : 0 < n) (bp : 0 < b)
    (F : Finset (Finset (Fin n))) (C δ u : ℝ) (v : ℕ)
    (hv : 0 < v) (hC : 0 ≤ C) (hd : 0 < δ) (hd1 : δ ≤ 1) (hu : 0 ≤ u)
    (growth : PolynomialGrowth F C v) (c : Fin b) :
    let K := max 1 ((C*((4*(v:ℝ)+3)/δ)^v)^2)
    let q := 2*(v:ℝ)*Real.log 16
    let B := u+2*Real.log K+2*q+1
    ∃ N₀ : Finset (Finset (Fin n)), N₀ ⊆ F ∧ (N₀.card:ℝ) ≤ K ∧
      ∃ bad : Finset (Fin n → Fin b), mass bad ≤ 2*Real.exp (-u) ∧
      ∀ w ∉ bad, ∀ H ∈ F, ∃ X ∈ N₀,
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
  refine ⟨path 0,pm 0,chain.trans ?_⟩
  unfold x
  simp only [div_eq_mul_inv,← inv_pow,← mul_sum]
  have hg := geom n
  have hinv : (2:ℝ)⁻¹ = 1/2 := by norm_num
  rw [hinv]
  change Real.sqrt (4*δ*n*B)*(∑ j ∈ range n,(1/2:ℝ)^j) ≤ 2*Real.sqrt (4*δ*n*B)
  linarith only [mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (4*δ*n*B))]

/-- Full centred-count supremum in a polynomial-growth trace class.
This is the concentration ingredient for fair tree splits and for the
sign-symmetrized thinning sample. It has no sample-size-dependent
entropy loss. -/
theorem polynomial_trace_full_supremum {n b : ℕ} (hn : 0 < n) (bp : 0 < b)
    (F : Finset (Finset (Fin n))) (C u : ℝ) (v : ℕ)
    (hv : 0 < v) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (growth : PolynomialGrowth F C v) (c : Fin b) :
    let K := max 1 ((C*(4*(v:ℝ)+3)^v)^2)
    let q := 2*(v:ℝ)*Real.log 16
    let B := u+2*Real.log K+2*q+1
    ∃ bad : Finset (Fin n → Fin b), mass bad ≤ 4*Real.exp (-u) ∧
      ∀ w ∉ bad, ∀ H ∈ F,
      |centeredCount H c w| ≤
        2*Real.sqrt (4*(n:ℝ)*B)+Real.sqrt (2*(n:ℝ)*(u+Real.log K)) := by
  classical
  let K := max 1 ((C*(4*(v:ℝ)+3)^v)^2)
  let q : ℝ := 2*(v:ℝ)*Real.log 16
  let B := u+2*Real.log K+2*q+1
  have K1 : 1 ≤ K := le_max_left _ _
  have Kp : 0 < K := by linarith
  have a0 : 0 ≤ Real.log K := Real.log_nonneg K1
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  let x := Real.sqrt (2*(n:ℝ)*(u+Real.log K))
  have xn : 0 ≤ x := Real.sqrt_nonneg _
  have H := polynomial_trace_chaining hn bp F C 1 u v hv hC (by norm_num) (by norm_num) hu growth c
  simp only [div_one,one_mul,mul_one] at H
  obtain ⟨N,NS,Ncard,bad0,bound0,chain⟩ := H
  have nc : (N.card:ℝ) ≤ K := Ncard
  let W (A : Finset (Fin n)) : Finset (Fin n → Fin b) :=
    univ.filter (fun w => x < |centeredCount A c w|)
  let bad1 := N.biUnion W
  have emptyC (w : Fin n → Fin b) : centeredCount ∅ c w = 0 := by
    simp [centeredCount,hits]
  have wmass (A : Finset (Fin n)) : mass (W A) ≤ 2*Real.exp (-(u+Real.log K)) := by
    have dist : ((separation A ∅).card:ℝ) ≤ n := by exact_mod_cast (show (separation A ∅).card ≤ n from by simpa using card_le_univ (separation A ∅))
    have H := increment_mass bp A ∅ c x n xn np dist
    simp_rw [emptyC,sub_zero] at H
    have expo : -x^2/(2*(n:ℝ)) = -(u+Real.log K) := by
      dsimp [x]; rw [Real.sq_sqrt (by positivity)]; field_simp
    rw [expo] at H
    exact H
  have bound1 : mass bad1 ≤ 2*Real.exp (-u) := by
    apply (massBiUnion _ _).trans
    calc
      _ ≤ ∑ _A ∈ N, 2*Real.exp (-(u+Real.log K)) := sum_le_sum (fun A _ => wmass A)
      _ = (N.card:ℝ)*(2*Real.exp (-(u+Real.log K))) := by simp
      _ ≤ K*(2*Real.exp (-(u+Real.log K))) := mul_le_mul_of_nonneg_right nc (by positivity)
      _ = _ := by rw [neg_add,Real.exp_add,Real.exp_neg (Real.log K),Real.exp_log Kp]; field_simp
  refine ⟨bad0∪bad1,?_,?_⟩
  · have H : mass (bad0∪bad1) ≤ mass bad0+mass bad1 := by
      unfold mass
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le bad0 bad1) (by positivity)
    linarith [bound0,bound1]
  · intro w hw A hA
    have hw0 : w ∉ bad0 := fun h => hw (mem_union_left _ h)
    have hw1 : w ∉ bad1 := fun h => hw (mem_union_right _ h)
    obtain ⟨X,hX,hCX⟩ := chain w hw0 A hA
    have xbound : |centeredCount X c w| ≤ x := by
      by_contra! h
      exact hw1 (mem_biUnion.mpr ⟨X,hX,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have triangle : |centeredCount A c w| ≤
      |centeredCount A c w-centeredCount X c w|+|centeredCount X c w| := by
      simpa using abs_add_le (centeredCount A c w-centeredCount X c w) (centeredCount X c w)
    exact triangle.trans (add_le_add hCX xbound)

end Vale.CompanionUpper
