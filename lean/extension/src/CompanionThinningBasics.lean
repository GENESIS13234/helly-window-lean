import CompanionLarge
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge
open scoped BigOperators

/-- Averages here always use all iid labelled words, not sampled
observations. -/
theorem thin_avg_mono {n b : ℕ} {F G : (Fin n → Fin b) → ℝ} (H : ∀ w,F w≤G w) :
    avg F ≤ avg G := div_le_div_of_nonneg_right (sum_le_sum fun w _ => H w) (by positivity)

private theorem thin_sum_div {ι : Type*} (S : Finset ι) (f : ι→ℝ) (x : ℝ) :
    (∑ i∈S,f i)/x = ∑ i∈S,f i/x := by simp only [div_eq_mul_inv,sum_mul]

theorem thin_avg_const {n b : ℕ} (bp : 0 < b) (x : ℝ) :
    avg (fun _w : Fin n → Fin b => x) = x := by
  have bn : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  simp [avg,bn]

theorem thin_avg_add {n b : ℕ} (F G : (Fin n → Fin b) → ℝ) :
    avg (fun w => F w+G w) = avg F+avg G := by
  simp [avg,sum_add_distrib,add_div]

theorem thin_avg_scale {n b : ℕ} (F : (Fin n → Fin b) → ℝ) (s : ℝ) :
    avg (fun w => s*F w) = s*avg F := by
  unfold avg
  rw [← mul_sum,mul_div_assoc]

theorem thin_avg_cons {n b : ℕ} (F : (Fin (n+1) → Fin b) → ℝ) :
    avg F = (∑ a, avg (fun w : Fin n → Fin b => F (Fin.cons (α := fun _ : Fin (n+1) => Fin b) a w)))/(b:ℝ) := by
  classical
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)).sum_comp F,
    Fintype.sum_prod_type,← thin_sum_div,pow_succ,div_div]
  rfl

/-- Mean zero under finite iid product measure. -/
theorem thin_sum_mean_zero {n b : ℕ} (bp : 0 < b) (g : Fin n → Fin b → ℝ)
    (zero : ∀ j, ∑ a, g j a = 0) :
    avg (fun w : Fin n → Fin b => ∑ j,g j (w j)) = 0 := by
  induction n with
  | zero => simp [thin_avg_const bp]
  | succ n ih =>
    rw [thin_avg_cons]
    have point (a : Fin b) :
        avg (fun w : Fin n → Fin b => ∑ j : Fin (n+1),g j ((Fin.cons (α := fun _ : Fin (n+1) => Fin b) a w) j)) = g 0 a := by
      have eq (w : Fin n → Fin b) :
        ∑ j : Fin (n+1),g j ((Fin.cons (α := fun _ : Fin (n+1) => Fin b) a w) j) = g 0 a+∑ j : Fin n,g j.succ (w j) := by
        rw [Fin.sum_univ_succ]
        simp
      simp_rw [eq]
      rw [thin_avg_add,thin_avg_const bp,ih (fun j a => g j.succ a) (fun j => zero j.succ),add_zero]
    simp_rw [point]
    rw [zero 0,zero_div]

/-- Sum of variances for independent, centred, finite variables. -/
theorem thin_sum_second_moment {n b : ℕ} (bp : 0 < b) (g : Fin n → Fin b → ℝ)
    (zero : ∀ j, ∑ a, g j a = 0) :
    avg (fun w : Fin n → Fin b => (∑ j,g j (w j))^2) =
      ∑ j, (∑ a,(g j a)^2)/(b:ℝ) := by
  induction n with
  | zero => simp [thin_avg_const bp]
  | succ n ih =>
    rw [thin_avg_cons,Fin.sum_univ_succ]
    let S (w : Fin n → Fin b) : ℝ := ∑ j : Fin n,g j.succ (w j)
    have sm : avg S = 0 := thin_sum_mean_zero bp (fun j a => g j.succ a) (fun j => zero j.succ)
    have sv : avg (fun w => (S w)^2) = ∑ j : Fin n,(∑ a,(g j.succ a)^2)/(b:ℝ) :=
      ih (fun j a => g j.succ a) (fun j => zero j.succ)
    have point (a : Fin b) :
        avg (fun w : Fin n → Fin b => (∑ j : Fin (n+1),g j ((Fin.cons (α := fun _ : Fin (n+1) => Fin b) a w) j))^2) =
          (g 0 a)^2 + avg (fun w => (S w)^2) := by
      have eq (w : Fin n → Fin b) :
        (∑ j : Fin (n+1),g j ((Fin.cons (α := fun _ : Fin (n+1) => Fin b) a w) j))^2 = (g 0 a)^2+(2*g 0 a)*S w+(S w)^2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,S]
        ring
      simp_rw [eq]
      rw [thin_avg_add,thin_avg_add,thin_avg_const bp,thin_avg_scale,sm,mul_zero,add_zero]
    simp_rw [point]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,add_div]
    have br : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
    rw [mul_comm (b:ℝ),mul_div_cancel_right₀ _ br,sv]

/-- Selection of the first k colours is a general Bernoulli(k/b)
experiment, with no assumption that k divides b. -/
def selectedCount {n b : ℕ} (H : Finset (Fin n)) (k : ℕ) (w : Fin n → Fin b) : ℕ :=
  (H.filter (fun j => (w j).val < k)).card

noncomputable def selectedCentered {n b : ℕ} (H : Finset (Fin n)) (k : ℕ)
    (w : Fin n → Fin b) : ℝ :=
  (selectedCount H k w:ℝ) - ((k:ℝ)/b)*(H.card:ℝ)

theorem selectedColours_card {b k : ℕ} (hk : k ≤ b) :
    (univ.filter (fun a : Fin b => a.val < k)).card = k := by
  classical
  let e : ↥(univ.filter (fun a : Fin b => a.val < k)) ≃ Fin k :=
    { toFun := fun a => ⟨a.val.val,(mem_filter.mp a.property).2⟩
      invFun := fun a => ⟨⟨a.val,a.isLt.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,a.isLt⟩⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Fin.ext rfl }
  have H := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fin] at H
  exact H

/-- Exact variance of a fixed trace in a sparse independent sample. -/
theorem selected_variance {n b k : ℕ} (bp : 0 < b) (hk : k ≤ b)
    (H : Finset (Fin n)) :
    avg (fun w : Fin n → Fin b => (selectedCentered H k w)^2) =
      (H.card:ℝ)*((k:ℝ)/b)*(1-(k:ℝ)/b) := by
  classical
  let p : ℝ := (k:ℝ)/b
  let X (a : Fin b) : ℝ := if a.val<k then 1 else 0
  let g (j : Fin n) (a : Fin b) : ℝ := if j∈H then X a-p else 0
  have br : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  have Xsum : ∑ a, X a = (k:ℝ) := by
    simp only [X,← sum_filter]
    simp [selectedColours_card hk]
  have Xsq (a : Fin b) : (X a)^2 = X a := by simp [X]
  have m0 (j : Fin n) : ∑ a,g j a = 0 := by
    by_cases hj : j∈H
    · simp only [g,hj,ite_true,sum_sub_distrib,Xsum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      dsimp [p]; field_simp <;> ring
    · simp [g,hj]
  have varX : (∑ a,(X a-p)^2)/(b:ℝ) = p*(1-p) := by
    have term (a : Fin b) : (X a-p)^2 = X a-2*p*X a+p^2 := by nlinarith only [Xsq a]
    simp_rw [term]
    rw [sum_add_distrib,sum_sub_distrib,Xsum,← mul_sum,Xsum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    dsimp [p]; field_simp; ring
  have eq (w : Fin n → Fin b) : ∑ j,g j (w j) = selectedCentered H k w := by
    simp only [g,sum_ite_mem,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold selectedCentered
    have sumX : ∑ j ∈ H,X (w j) = (selectedCount H k w:ℝ) := by
      simp [X,selectedCount,← sum_filter]
    rw [sumX]; dsimp [p]; ring
  simp_rw [← eq]
  rw [thin_sum_second_moment bp g m0]
  have point (j : Fin n) : (∑ a,(g j a)^2)/(b:ℝ) = if j∈H then p*(1-p) else 0 := by
    by_cases hj : j∈H <;> simp [g,hj,varX]
  simp_rw [point]
  rw [sum_ite_mem,univ_inter]
  simp only [sum_const,nsmul_eq_mul]
  dsimp [p]; ring

open Classical in
theorem selected_chebyshev {n b k : ℕ} (bp : 0 < b) (hk : k ≤ b)
    (H : Finset (Fin n)) (L : ℝ) (Lp : 0 < L) :
    avg (fun w : Fin n → Fin b => if L < |selectedCentered H k w| then (1:ℝ) else 0) ≤
      ((n:ℝ)*(k:ℝ)/b)/L^2 := by
  have br : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have p0 : 0 ≤ (k:ℝ)/b := by positivity
  have p1 : (k:ℝ)/b ≤ 1 := (div_le_one br).2 (Nat.cast_le.mpr hk)
  have point (w : Fin n → Fin b) :
      (if L < |selectedCentered H k w| then (1:ℝ) else 0) ≤
        (selectedCentered H k w)^2/L^2 := by
    split_ifs with h
    · apply (le_div_iff₀ (sq_pos_of_pos Lp)).2
      rw [one_mul]
      have H := sq_le_sq₀ Lp.le (abs_nonneg (selectedCentered H k w))
      rw [sq_abs] at H
      exact H.mpr h.le
    · positivity
  calc
    _ ≤ avg (fun w : Fin n → Fin b => (selectedCentered H k w)^2/L^2) := thin_avg_mono point
    _ = ((H.card:ℝ)*((k:ℝ)/b)*(1-(k:ℝ)/b))/L^2 := by
      simp only [div_eq_mul_inv,mul_comm _ ((L^2)⁻¹)]
      rw [thin_avg_scale,selected_variance bp hk]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg L)
      have Hn : (H.card:ℝ) ≤ n := by exact_mod_cast (show H.card ≤ n from by simpa using H.card_le_univ)
      have M := mul_le_mul_of_nonneg_right Hn p0
      have B := mul_le_mul_of_nonneg_left (show 1-(k:ℝ)/b≤1 from by linarith) (show 0≤(H.card:ℝ)*((k:ℝ)/b) by positivity)
      exact (B.trans (by simpa only [mul_one] using M)).trans_eq (by ring)
/-- Pair expectation for two independent b-colour words. Coordinates
carry pairs of labels; the normalization is b^(2n). -/
noncomputable def pairedAvg {n b : ℕ} (F : (Fin n → Fin b × Fin b) → ℝ) : ℝ :=
  (∑ p,F p)/((b:ℝ)^2)^n

def pairedEquiv {n b : ℕ} :
    ((Fin n → Fin b) × (Fin n → Fin b)) ≃ (Fin n → Fin b × Fin b) where
  toFun w j := (w.1 j,w.2 j)
  invFun p := (fun j => (p j).1,fun j => (p j).2)
  left_inv w := rfl
  right_inv p := by funext j; exact Prod.eta _

theorem pairedAvg_nested {n b : ℕ} (F : (Fin n → Fin b × Fin b) → ℝ) :
    pairedAvg F = avg (fun w : Fin n → Fin b =>
      avg (fun z : Fin n → Fin b => F (fun j => (w j,z j)))) := by
  classical
  unfold pairedAvg avg
  rw [← pairedEquiv.sum_comp F,Fintype.sum_prod_type]
  simp only [pairedEquiv,Equiv.coe_fn_mk,div_eq_mul_inv,← sum_mul]
  have eq : ((b:ℝ)^2)^n=(b:ℝ)^n*(b:ℝ)^n := by rw [← pow_mul,Nat.mul_comm 2 n,pow_mul,pow_two]
  rw [eq,mul_inv_rev]
  ring

theorem pairedAvg_mono {n b : ℕ} {F G : (Fin n → Fin b × Fin b) → ℝ}
    (H : ∀ p,F p≤G p) : pairedAvg F ≤ pairedAvg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun p _ => H p) (by positivity)

theorem pairedAvg_const {n b : ℕ} (bp : 0 < b) (x : ℝ) :
    pairedAvg (fun _p : Fin n → Fin b×Fin b => x) = x := by
  rw [pairedAvg_nested,thin_avg_const bp]
  simp_rw [thin_avg_const bp]

theorem pairedAvg_add {n b : ℕ} (F G : (Fin n → Fin b×Fin b) → ℝ) :
    pairedAvg (fun p => F p+G p) = pairedAvg F+pairedAvg G := by
  simp [pairedAvg,sum_add_distrib,add_div]

theorem pairedAvg_scale {n b : ℕ} (F : (Fin n → Fin b×Fin b) → ℝ) (s : ℝ) :
    pairedAvg (fun p=>s*F p) = s*pairedAvg F := by
  unfold pairedAvg; rw [← mul_sum,mul_div_assoc]

noncomputable def pairedDifference {n b : ℕ} (H : Finset (Fin n)) (k : ℕ)
    (p : Fin n → Fin b×Fin b) : ℝ :=
  (selectedCount H k (fun j => (p j).1):ℝ)-
  (selectedCount H k (fun j => (p j).2):ℝ)

def thinningBad {n b : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) (L : ℝ) (w : Fin n → Fin b)
    : Prop := ∃ H ∈ F, L < |selectedCentered H k w|

def differenceBad {n b : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) (L : ℝ)
    (p : Fin n → Fin b×Fin b) : Prop := ∃ H ∈ F,L < |pairedDifference H k p|

open Classical in
/-- Symmetrization via an independent copy. The original sample chooses
a violating trace, while the copy is close to its mean on that single
fixed trace with probability at least one half. -/
theorem thinning_symmetrize {n b k : ℕ} (bp : 0 < b) (hk : k ≤ b)
    (F : Finset (Finset (Fin n))) (L : ℝ) (Lp : 0 < L)
    (LV : 2*((n:ℝ)*(k:ℝ)/b) ≤ L^2) :
    avg (fun w : Fin n → Fin b => if thinningBad F k (2*L) w then (1:ℝ) else 0)
      ≤ 2*pairedAvg (fun p : Fin n → Fin b×Fin b => if differenceBad F k L p then (1:ℝ) else 0) := by
  have f (w : Fin n → Fin b) :
      (if thinningBad F k (2*L) w then (1:ℝ) else 0) ≤
      2*avg (fun z : Fin n → Fin b =>
        if differenceBad F k L (fun j => (w j,z j)) then 1 else 0) := by
    by_cases hw : thinningBad F k (2*L) w
    · rw [if_pos hw]
      obtain ⟨H,hH,hviol⟩ := hw
      have cheb := selected_chebyshev bp hk H L Lp
      have chebHalf : avg (fun z : Fin n → Fin b =>
          if L < |selectedCentered H k z| then (1:ℝ) else 0) ≤ 1/2 :=
        cheb.trans ((div_le_iff₀ (sq_pos_of_pos Lp)).2 (by linarith))
      have point (z : Fin n → Fin b) :
          (1:ℝ) ≤ (if L < |selectedCentered H k z| then 1 else 0)+
          (if differenceBad F k L (fun j => (w j,z j)) then 1 else 0) := by
        by_cases hz : L < |selectedCentered H k z|
        · simp [hz]; split_ifs <;> norm_num
        · have hdif : L < |selectedCentered H k w-selectedCentered H k z| := by
            have tri := abs_add_le (selectedCentered H k w-selectedCentered H k z) (selectedCentered H k z)
            rw [sub_add_cancel] at tri
            linarith only [hviol,le_of_not_gt hz,tri]
          have HE : pairedDifference H k (fun j => (w j,z j)) =
              selectedCentered H k w-selectedCentered H k z := by
            unfold pairedDifference selectedCentered
            simp only [Prod.fst,Prod.snd]
            ring
          have HB : differenceBad F k L (fun j => (w j,z j)) := ⟨H,hH,HE.symm ▸ hdif⟩
          simp [hz,HB]
      have Havg := thin_avg_mono point
      rw [thin_avg_const bp,thin_avg_add] at Havg
      linarith
    · rw [if_neg hw]
      apply mul_nonneg (by norm_num)
      unfold avg; positivity
  calc
    _ ≤ avg (fun w : Fin n → Fin b => 2*avg (fun z : Fin n → Fin b =>
      if differenceBad F k L (fun j => (w j,z j)) then 1 else 0)) := thin_avg_mono f
    _ = _ := by rw [thin_avg_scale,pairedAvg_nested]

def disagreementSupport {n b : ℕ} (k : ℕ) (p : Fin n → Fin b×Fin b) : Finset (Fin n) :=
  univ.filter (fun j => ¬ ((p j).1.val<k ↔ (p j).2.val<k))

def disagreeColours {b : ℕ} (k : ℕ) : Finset (Fin b×Fin b) :=
  univ.filter (fun p => ¬ (p.1.val<k ↔ p.2.val<k))

theorem disagreeColours_card {b k : ℕ} (hk : k≤b) :
    (disagreeColours (b:=b) k).card = 2*k*(b-k) := by
  classical
  let A : Finset (Fin b) := univ.filter (fun a => a.val<k)
  let B : Finset (Fin b) := univ\A
  have Aeq : A.card=k := selectedColours_card hk
  have Beq : B.card=b-k := by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Aeq]
  have eq : disagreeColours (b:=b) k = (A×ˢB)∪(B×ˢA) := by
    ext p
    simp only [disagreeColours,mem_filter,mem_univ,true_and,mem_union,mem_product,A,B,mem_sdiff]
    tauto
  have disj : Disjoint (A×ˢB) (B×ˢA) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (mem_sdiff.mp ((mem_product.mp hp).2)).2 ((mem_product.mp hq).2)
  rw [eq,card_union_of_disjoint disj,card_product,card_product,Aeq,Beq]
  ring

/-- The independent two-sample disagreement support is binomial with
parameter 2p(1-p). This is its exact PGF, derived by the product sum. -/
theorem disagreement_pgf {n b k : ℕ} (bp : 0 < b) (hk : k ≤ b) (z : ℝ) :
    pairedAvg (fun p : Fin n → Fin b×Fin b => z^(disagreementSupport k p).card) =
      (1+((2*k*(b-k):ℕ):ℝ)/(b:ℝ)^2*(z-1))^n := by
  classical
  let D := disagreeColours (b:=b) k
  let f (p : Fin b×Fin b) : ℝ := if p∈D then z else 1
  have prod (p : Fin n → Fin b×Fin b) :
      (∏ j,f (p j)) = z^(disagreementSupport k p).card := by
    change (∏ j, f (p j)) = _
    have eq (j : Fin n) : f (p j) = if j∈disagreementSupport k p then z else 1 := by
      simp [f,D,disagreeColours,disagreementSupport]
    simp_rw [eq]
    simp [prod_ite_mem]
  have cardD : D.card=2*k*(b-k) := disagreeColours_card hk
  have sumF : ∑ p,f p = ((b:ℝ)^2)+((D.card:ℝ))*(z-1) := by
    have eq (p : Fin b×Fin b) : f p = 1+(if p∈D then z-1 else 0) := by simp [f]; split_ifs <;> ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_ite_mem,univ_inter]
    simp [Fintype.card_prod,pow_two]
    ring
  unfold pairedAvg
  rw [← sum_congr rfl (fun p _ => prod p),← Fintype.prod_sum (fun _ : Fin n => f)]
  rw [prod_const,card_univ,Fintype.card_fin,sumF,cardD,← div_pow]
  congr 1
  have br : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  field_simp

open Classical in
/-- Exponential support-size estimate with a transparent constant.
For V=nk/b, disagreement size greater than 8V has probability ≤exp(-2V). -/
theorem disagreement_support_tail {n b k : ℕ} (bp : 0 < b) (hk : k≤b) :
    let V := (n:ℝ)*(k:ℝ)/b
    pairedAvg (fun p : Fin n → Fin b×Fin b => if 8*V < (disagreementSupport k p).card then (1:ℝ) else 0)
      ≤ Real.exp (-2*V) := by
  let V := (n:ℝ)*(k:ℝ)/b
  have Vn : 0 ≤ V := by dsimp [V]; positivity
  have br : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have log2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  let a : ℝ := ((2*k*(b-k):ℕ):ℝ)/(b:ℝ)^2
  have an : 0 ≤ a := by dsimp [a]; positivity
  have aBound : a*(n:ℝ) ≤ 2*V := by
    have bk : (b-k:ℕ) ≤ b := Nat.sub_le _ _
    have hbc : ((b-k:ℕ):ℝ) ≤ b := Nat.cast_le.mpr bk
    dsimp [a,V]
    push_cast
    rw [Nat.cast_sub hk]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (k:ℝ))]
  have mgf : pairedAvg (fun p : Fin n → Fin b×Fin b => (2:ℝ)^(disagreementSupport k p).card)
        ≤ Real.exp (2*V) := by
    rw [disagreement_pgf bp hk]
    simp only [show (2:ℝ)-1=1 by norm_num,mul_one]
    change (1+a)^n ≤ _
    calc
      _ ≤ (Real.exp a)^n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) _
      _ = Real.exp ((n:ℝ)*a) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have point (p : Fin n → Fin b×Fin b) :
      (if 8*V < (disagreementSupport k p).card then (1:ℝ) else 0) ≤
      Real.exp (-4*V)*(2:ℝ)^(disagreementSupport k p).card := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,← Real.exp_add]
    split_ifs with hp
    · rw [← Real.exp_zero,Real.exp_le_exp]
      have H := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (disagreementSupport k p).card)
      linarith
    · positivity
  calc
    _ ≤ pairedAvg (fun p : Fin n → Fin b×Fin b => Real.exp (-4*V)*(2:ℝ)^(disagreementSupport k p).card) :=
      pairedAvg_mono point
    _ = Real.exp (-4*V)*pairedAvg (fun p : Fin n → Fin b×Fin b => (2:ℝ)^(disagreementSupport k p).card) := pairedAvg_scale _ _
    _ ≤ Real.exp (-4*V)*Real.exp (2*V) := mul_le_mul_of_nonneg_left mgf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Vale.CompanionUpper
