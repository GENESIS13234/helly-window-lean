import CompanionTargets
import Vale.WindowLower
import Vale.WindowLog
import Vale.WindowAsymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact iid one-hot negative dependence for arbitrary site subsets,
not merely the integer occupancy of a single site. This is the event
dependence needed in the companion manuscript's large-deviations proof. -/
namespace Vale.CompanionLarge
open Finset
open scoped BigOperators
open Classical in
attribute [local instance] propDecidable

noncomputable def avg {n r : ℕ} (F : (Fin n → Fin r) → ℝ) : ℝ :=
  (∑ w, F w) / (r : ℝ)^n

private theorem sum_divR {ι : Type*} (S : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ S, f i) / x = ∑ i ∈ S, f i / x := by simp only [div_eq_mul_inv, sum_mul]

private theorem avg_cons {n r : ℕ} (F : (Fin (n+1) → Fin r) → ℝ) :
    avg F = (∑ c, avg (fun w : Fin n → Fin r => F (Fin.cons c w))) / r := by
  classical
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin r)).sum_comp F, Fintype.sum_prod_type,
    ← sum_divR, pow_succ, div_div]
  rfl

private theorem avg_mono {n r : ℕ} {F G : (Fin n → Fin r) → ℝ} (H : ∀ w, F w ≤ G w) :
    avg F ≤ avg G := div_le_div_of_nonneg_right (sum_le_sum fun w _ => H w) (by positivity)

private theorem avg_nonneg {n r : ℕ} {F : (Fin n → Fin r) → ℝ} (H : ∀ w, 0 ≤ F w) :
    0 ≤ avg F := div_nonneg (sum_nonneg fun w _ => H w) (by positivity)

private theorem avg_zero {r : ℕ} (F : (Fin 0 → Fin r) → ℝ) : avg F = F Fin.elim0 := by
  classical
  simpa only [avg,pow_zero,div_one,Fintype.sum_unique] using congrArg F (Subsingleton.elim default Fin.elim0)

private theorem prod_sub_first_order {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a d : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (hle : ∀ i, d i ≤ a i) :
    (∏ i ∈ S, a i) - (∑ i ∈ S, d i * ∏ j ∈ S.erase i, a j) ≤
    ∏ i ∈ S, (a i - d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx, erase_insert hx]
    have rest : (∑ i ∈ S, d i * ∏ j ∈ (insert x S).erase i, a j) =
        a x * ∑ i ∈ S, d i * ∏ j ∈ S.erase i, a j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [erase_insert_of_ne (show x ≠ i by rintro rfl; exact hx hi),
        prod_insert (fun he => hx (erase_subset i S he))]
      ring
    rw [rest]
    have hp : 0 ≤ a x - d x := sub_nonneg.mpr (hle x)
    have hs : 0 ≤ ∑ i ∈ S, d i * ∏ j ∈ S.erase i, a j :=
      sum_nonneg (fun i _ => mul_nonneg (hd i) (prod_nonneg (fun j _ => ha j)))
    nlinarith only [mul_le_mul_of_nonneg_left ih hp, mul_nonneg (hd x) hs]

private theorem oneHot_sub {r : ℕ} (hr : 0 < r) (a d : Fin r → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (hle : ∀ i, d i ≤ a i) :
    (∑ c, ∏ i, (a i - if c = i then d i else 0)) / r ≤ ∏ i, (a i - d i / r) := by
  classical
  have rp : (0 : ℝ) < r := by exact_mod_cast hr
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hr
  have term (c : Fin r) : (∏ i, (a i - if c = i then d i else 0)) =
      (∏ i, a i) - d c * ∏ i ∈ univ.erase c, a i := by
    rw [← mul_prod_erase _ _ (mem_univ c), if_pos rfl, sub_mul]
    have he : (∏ i ∈ univ.erase c, (a i - if c = i then d i else 0)) =
        ∏ i ∈ univ.erase c, a i := by
      apply prod_congr rfl
      intro i hi
      rw [if_neg (mem_erase.mp hi).1.symm,sub_zero]
    rw [he, mul_prod_erase _ _ (mem_univ c)]
  simp_rw [term]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ rp.ne', sum_divR]
  convert prod_sub_first_order univ a (fun i => d i / r) ha
    (fun i => div_nonneg (hd i) rp.le)
    (fun i => (div_le_self (hd i) r1).trans (hle i)) using 1
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def indicated {n r : ℕ} (w : Fin n → Fin r) (c : Fin r) : Fin n → Bool :=
  fun j => decide (w j = c)

private theorem indicated_cons {n r : ℕ} (a c : Fin r) (w : Fin n → Fin r) :
    indicated (Fin.cons a w) c = Fin.cons (decide (a = c)) (indicated w c) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [indicated]

/-- The exact finite probability negative-dependence inequality for
arbitrary nonnegative decreasing functions of each colour's full
indicator vector. This allows a halfspace supremum event, which is not
a function of the total occupancy alone. -/
theorem indicator_neg_prod {r : ℕ} (hr : 0 < r) (n : ℕ)
    (f : Fin r → (Fin n → Bool) → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hm : ∀ i, Antitone (f i)) :
    avg (fun w : Fin n → Fin r => ∏ i, f i (indicated w i)) ≤
    ∏ i, avg (fun w : Fin n → Fin r => f i (indicated w i)) := by
  classical
  induction n with
  | zero => simp only [avg_zero, le_refl]
  | succ n ih =>
    let a (i : Fin r) := avg (fun w : Fin n → Fin r => f i (Fin.cons false (indicated w i)))
    let b (i : Fin r) := avg (fun w : Fin n → Fin r => f i (Fin.cons true (indicated w i)))
    let d (i : Fin r) := a i - b i
    have rp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have ha (i) : 0 ≤ a i := avg_nonneg (fun _ => hf _ _)
    have hb (i) : 0 ≤ b i := avg_nonneg (fun _ => hf _ _)
    have hd (i) : 0 ≤ d i := sub_nonneg.mpr (avg_mono (fun w => hm i (by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp)))
    have hle (i) : d i ≤ a i := sub_le_self _ (hb i)
    let f' (c i : Fin r) (x : Fin n → Bool) := f i (Fin.cons (decide (c = i)) x)
    have split (c i : Fin r) : avg (fun w : Fin n → Fin r => f' c i (indicated w i)) =
        a i - (if c = i then d i else 0) := by
      by_cases h : c = i <;> simp [f',h,d,a,b]
    have marginal (i : Fin r) : avg (fun w : Fin (n+1) → Fin r => f i (indicated w i)) =
        a i - d i / r := by
      rw [avg_cons]
      simp_rw [indicated_cons]
      change (∑ c, avg (fun w : Fin n → Fin r => f' c i (indicated w i))) / r = _
      simp_rw [split]
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ rp.ne']
      simp
    simp_rw [marginal]
    rw [avg_cons]
    simp_rw [indicated_cons]
    apply le_trans _ (oneHot_sub hr a d ha hd hle)
    apply div_le_div_of_nonneg_right _ rp.le
    apply sum_le_sum
    intro c _
    have hm' (i) : Antitone (f' c i) := by
      intro x y hxy
      apply hm i
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simpa using hxy k
    have bound := ih (f' c) (fun i x => hf _ _) hm'
    simpa only [split] using bound

/-- An indicator-event corollary. Independence is only of labels, not of colour
classes. Taking the event to be True for unused colours gives any subfamily. -/
theorem decreasing_events {r : ℕ} (hr : 0 < r) (n : ℕ)
    (A : Fin r → (Fin n → Bool) → Prop)
    (hA : ∀ i x y, x ≤ y → A i y → A i x) :
    let f (i : Fin r) (x : Fin n → Bool) := if A i x then (1:ℝ) else 0
    avg (fun w : Fin n → Fin r => if ∀ i, A i (indicated w i) then (1:ℝ) else 0) ≤
      ∏ i, avg (fun w : Fin n → Fin r => f i (indicated w i)) := by
  classical
  dsimp
  let f (i : Fin r) (x : Fin n → Bool) := if A i x then (1:ℝ) else 0
  have hm (i) : Antitone (f i) := by
    intro x y h
    by_cases hp : A i y
    · simp [f,hp,hA i x y h hp]
    · simp [f,hp]
      split <;> norm_num
  have hn (i x) : 0 ≤ f i x := by dsimp [f]; split <;> norm_num
  have E := indicator_neg_prod hr n f hn hm
  convert E using 1
  congr 1
  funext w
  simp [f,Fintype.prod_boole]

/-- Clipped Chernoff coefficient's exact un-clipped MGF identity on every
fixed halfspace trace, with no asymptotic approximation. -/
noncomputable def eta (b : ℝ) (lam : ℝ) : ℝ :=
  -b * Real.log (1 - (1 - Real.exp (-lam)) / b)

noncomputable def score {n r : ℕ} (T : Finset (Fin n)) (c : Fin r)
    (w : Fin n → Fin r) (lam : ℝ) : ℝ :=
  eta (r : ℝ) lam * (T.card : ℝ)/(r : ℝ) -
     lam * (Vale.WindowUpper.hits T c w : ℝ)

theorem score_mgf {n r : ℕ} (hr : 0 < r) (T : Finset (Fin n)) (c : Fin r) (lam : ℝ) :
    avg (fun w => Real.exp (score T c w lam)) = 1 := by
  classical
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hr
  let z := Real.exp (-lam)
  let u := 1 - (1-z) / (r : ℝ)
  have up : 0 < u := by
    dsimp [u]
    rw [sub_div' rp.ne']
    exact div_pos (by linarith [Real.exp_pos (-lam)]) rp
  have normalizer : eta r lam * (T.card : ℝ)/(r : ℝ) =
      -(T.card : ℝ)*Real.log u := by
    dsimp [eta,u,z]
    field_simp
  have point (w : Fin n → Fin r) :
      Real.exp (score T c w lam) =
        Real.exp (-(T.card : ℝ)*Real.log u) * z^(Vale.WindowUpper.hits T c w) := by
    rw [score,normalizer, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold avg
  simp_rw [point]
  rw [← mul_sum, mul_div_assoc, Vale.WindowUpper.occupancyPGF T c hr z]
  change Real.exp (-(T.card : ℝ)*Real.log u) * u ^ T.card = _
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log up, inv_mul_cancel₀ (pow_ne_zero _ up.ne')]

/-- Fixed-test exponential tail. The missing statistical work of the
manuscript's one-colour lemma is precisely how to make this estimate
uniform in all traces using a rate-dependent net with no n-dependent loss. -/
theorem score_tail {n r : ℕ} (hr : 0 < r) (T : Finset (Fin n)) (c : Fin r)
    (lam threshold : ℝ) :
    avg (fun w => if threshold ≤ score T c w lam then 1 else 0) ≤
      Real.exp (-threshold) := by
  classical
  have point (w : Fin n → Fin r) :
      (if threshold ≤ score T c w lam then (1:ℝ) else 0) ≤
      Real.exp (-threshold) * Real.exp (score T c w lam) := by
    rw [← Real.exp_add]
    split_ifs with h
    · rw [← Real.exp_zero, Real.exp_le_exp]
      linarith
    · positivity
  calc
    _ ≤ avg (fun w => Real.exp (-threshold) * Real.exp (score T c w lam)) := avg_mono point
    _ = _ := by
      unfold avg
      rw [← mul_sum,mul_div_assoc]
      change Real.exp (-threshold) * avg (fun w => Real.exp (score T c w lam)) = _
      rw [score_mgf hr, mul_one]

/-- The one-hot negative dependence applies to whole families of trace
scores, not just to fixed counts. Thus the manuscript's joint upper-tail
product step is valid without assuming independent colours. -/
theorem joint_score_events {n r : ℕ} (hr : 0 < r)
    (T : Fin r → Finset (Finset (Fin n))) (lam : ℝ) (hl : 0 ≤ lam)
    (u : Fin r → ℝ) :
    avg (fun w : Fin n → Fin r =>
      if ∀ i, ∃ A ∈ T i, u i ≤ score A i w lam then 1 else 0) ≤
    ∏ i, avg (fun w : Fin n → Fin r =>
      if ∃ A ∈ T i, u i ≤ score A i w lam then 1 else 0) := by
  classical
  let B (i : Fin r) (x : Fin n → Bool) : Prop :=
    ∃ A ∈ T i, u i ≤ eta (r:ℝ) lam*(A.card:ℝ)/(r:ℝ) -
      lam * ((A.filter (fun j => x j = true)).card : ℝ)
  have hc (i : Fin r) (x y : Fin n → Bool) (hxy : x ≤ y) :
      B i y → B i x := by
    rintro ⟨A,hA,hu⟩
    refine ⟨A,hA,hu.trans ?_⟩
    have subs : A.filter (fun j => x j = true) ⊆ A.filter (fun j => y j = true) := by
      intro j hj
      obtain ⟨jA,xtrue⟩ := mem_filter.mp hj
      have le := hxy j
      rw [xtrue] at le
      have ytrue : y j = true := by
        cases hy : y j
        · rw [hy] at le
          exact False.elim ((by decide : ¬(true ≤ false)) le)
        · rfl
      exact mem_filter.mpr ⟨jA,ytrue⟩
    have H : ((A.filter (fun j => x j = true)).card : ℝ) ≤
        ((A.filter (fun j => y j = true)).card : ℝ) := by exact_mod_cast card_le_card subs
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left H hl) _
  have main := decreasing_events hr n B hc
  have eq (w : Fin n → Fin r) (i : Fin r) :
      B i (indicated w i) ↔ ∃ A ∈ T i, u i ≤ score A i w lam := by
    simp only [B,score,Vale.WindowUpper.hits,indicated,decide_eq_true_eq]
  simpa only [eq] using main

/-- Exact common-sum equal division of labels; each size is one of
floor(n/h) or floor(n/h)+1. -/
theorem balancedSites {h n : ℕ} (hh : 0 < h) :
    ∃ N : Fin h → ℕ, ∑ i, N i = n ∧ ∀ i, N i ≤ n/h + 1 := by
  classical
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h))) (n := n%h)
    (by simpa using (Nat.mod_lt n hh).le)
  refine ⟨fun i => n/h + if i ∈ S then 1 else 0, ?_, ?_⟩
  · rw [sum_add_distrib]
    simp [hS, Nat.div_add_mod]
  · intro i
    dsimp
    split <;> omega

private theorem occ_cons {n r : ℕ} (a c : Fin r) (w : Fin n → Fin r) :
    Vale.WindowLower.occ (Fin.cons a w) c =
    Vale.WindowLower.occ w c + (if a = c then 1 else 0) := by
  unfold Vale.WindowLower.occ
  have he {N : ℕ} (v : Fin N → Fin r) : (univ.filter (fun j => v j = c)).card =
      ∑ j, (if v j = c then 1 else 0 : ℕ) := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) (fun j => v j = c) univ)
  rw [he,he]
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

/-- Adding independent labels can only reduce a fixed-colour shortage
probability. This justifies using one common maximal site size. -/
theorem marginalLow_succ {n r k : ℕ} (hr : 0 < r) (c : Fin r) :
    Vale.WindowLower.marginalLow (n+1) k c ≤ Vale.WindowLower.marginalLow n k c := by
  classical
  change avg (fun w : Fin (n+1) → Fin r =>
    if Vale.WindowLower.occ w c ≤ k then 1 else 0) ≤
    avg (fun w : Fin n → Fin r => if Vale.WindowLower.occ w c ≤ k then 1 else 0)
  rw [avg_cons]
  simp_rw [occ_cons]
  have aux (a : Fin r) :
      avg (fun w : Fin n → Fin r =>
        if Vale.WindowLower.occ w c + (if a = c then 1 else 0) ≤ k then 1 else 0) ≤
      avg (fun w : Fin n → Fin r => if Vale.WindowLower.occ w c ≤ k then 1 else 0) := by
    apply avg_mono
    intro w
    by_cases h : Vale.WindowLower.occ w c + (if a = c then 1 else 0) ≤ k
    · have h' : Vale.WindowLower.occ w c ≤ k := by omega
      simp [h,h']
    · simp [h]
      split <;> norm_num
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  apply (div_le_iff₀ rp).mpr
  calc
    _ ≤ ∑ _ : Fin r, avg (fun w : Fin n → Fin r => if Vale.WindowLower.occ w c ≤ k then 1 else 0) :=
      sum_le_sum fun a _ => aux a
    _ = _ := by simp [mul_comm]

theorem marginalLow_mono {N M r k : ℕ} (hr : 0 < r) (c : Fin r) (hNM : N ≤ M) :
    Vale.WindowLower.marginalLow M k c ≤ Vale.WindowLower.marginalLow N k c := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (marginalLow_succ hr c).trans ih

/-- Equation (simplex) of the companion proof, in a general restricted
Helly domain, with the sole remaining numerical hypothesis being a
one-colour binomial shortage lower bound at the largest site. -/
theorem simplex_from_marginal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {h n r t : ℕ} (hh : 0 < h)
    (hel : Vale.RestrictedHelly E h) (hr : 0 < r) (q : ℝ) (hq : 0 ≤ q)
    (low : ∀ c : Fin r, q ≤ Vale.WindowLower.marginalLow (n/h+1) (t/h) c) :
    (1-Real.exp (-(r:ℝ)*q))^h ≤ 1 - Vale.windowWorst E r t n := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨N,hN,hbal⟩ := balancedSites (n := n) hh
  let k : Fin h → ℕ := fun _ => t/h
  have sk : ∑ i, k i ≤ t := by
    simpa [k] using Nat.mul_div_le t h
  have lower (i : Fin h) : 1-Real.exp (-((s+1:ℕ):ℝ)*q) ≤
      ((Vale.WindowLower.shortSite (N i) (s+1) (k i)).card : ℝ)/((s+1:ℕ):ℝ)^N i := by
    rw [neg_mul]
    apply Vale.WindowLower.siteShortage hr q
    intro c
    exact (low c).trans (marginalLow_mono hr c (hbal i))
  have pos : 0 ≤ 1-Real.exp (-((s+1:ℕ):ℝ)*q) := by
    rw [sub_nonneg,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hq
  have prodLb := prod_le_prod₀ (s:= (univ:Finset (Fin h))) (fun _ _ => pos) (fun i _ => lower i)
  rw [prod_const,card_univ,Fintype.card_fin] at prodLb
  exact prodLb.trans (Vale.WindowLower.siteProduct_le_worst E hh hel N k hN sk
    (Vale.windowBad E (s+1) t n) (Vale.windowBad_spec E (s+1) t n)
    (Vale.windowWorst E (s+1) t n) (Vale.windowWorst_spec E ne (s+1) t n (by omega)))

/-- Translate the simplex failure lower bound to its two regimes
min(y,y^h); the fixed-tolerance proof already treated y≥1, while the
small-y regime is established here for all h. -/
theorem log_lower_min (h : ℕ) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ y p : ℝ, 0 ≤ y → 0 < p →
      (1-Real.exp (-y))^h ≤ 1-p →
        c * min y (y^h) ≤ -Real.log p := by
  obtain ⟨c,hc,H⟩ := Vale.Window.log_lower_of_failure_lower h hh 1 zero_lt_one
  refine ⟨min c ((1/2:ℝ)^h), lt_min hc (by positivity), ?_⟩
  intro y p hy hp hfail
  by_cases hy1 : 1 ≤ y
  · have bd := H y p hy1 hp (by simpa using hfail)
    calc
      _ ≤ c * y := mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hy (pow_nonneg hy _)) hc.le
      _ ≤ _ := bd
  · have hy1' : y ≤ 1 := le_of_not_ge hy1
    have em : Real.exp (-y) ≤ 1-y/2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        _ ≤ (1-y/2)*(1+y) := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1')]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (by linarith)
    have q := pow_le_pow_left₀ (show 0 ≤ y/2 from by positivity)
      (show y/2 ≤ 1-Real.exp (-y) from by linarith) h
    have cpy : min c ((1/2:ℝ)^h) * min y (y^h) ≤ (y/2)^h := by
      calc
        _ ≤ (1/2:ℝ)^h * y^h :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hy (pow_nonneg hy _)) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    linarith only [cpy, q, hfail, Real.log_le_sub_one_of_pos hp]

/-- Exactly the zero-tolerance branch of the binomial rate. -/
noncomputable def zeroRate (r n : ℕ) : ℝ :=
  -(n : ℝ)*Real.log (1-1/(r:ℝ))

/-- One-vertex lower bound at tolerance zero. Unlike fixed-window
Poissonization, this holds for every n and r≥2 without the cutoff n≤r². -/
theorem zero_marginal_binomial {h n r : ℕ} (hh : 0 < h) (hr : 2 ≤ r)
    (c : Fin r) :
    (1/2:ℝ)*Real.exp (-zeroRate r n/(h:ℝ)) ≤
      Vale.WindowLower.marginalLow (n/h+1) 0 c := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  let b : ℝ := 1-1/(r:ℝ)
  have bhalf : (1/2:ℝ) ≤ b := by
    dsimp [b]
    have H : (1:ℝ)/r ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
    linarith
  have bp : 0 < b := by linarith
  have b1 : b ≤ 1 := by dsimp[b]; linarith [one_div_pos.mpr rp]
  have lb : Real.log b ≤ 0 := Real.log_nonpos bp.le b1
  have Nbound : ((n/h+1 : ℕ):ℝ) ≤ (n:ℝ)/h + 1 := by
    rw [Nat.cast_add,Nat.cast_one]
    have z : ((n/h : ℕ):ℝ) ≤ (n:ℝ)/h := by
      rw [le_div_iff₀ hp]
      exact_mod_cast (Nat.div_mul_le_self n h)
    linarith
  have low : b * Real.exp (-zeroRate r n/(h:ℝ)) ≤ b^(n/h+1) := by
    rw [← Real.exp_log bp, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change Real.log b + -(-(n:ℝ)*Real.log b)/(h:ℝ) ≤ ((n/h+1:ℕ):ℝ)*Real.log b
    calc
      _ = ((n:ℝ)/h+1)*Real.log b := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right Nbound lb
  have exact_hit := Vale.WindowLower.exactHits_le_low (n := n/h+1) (r := r) 0 c
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul] at exact_hit
  have prob : b^(n/h+1) = (((r-1)^(n/h+1) : ℕ):ℝ)/(r:ℝ)^(n/h+1) := by
    dsimp [b]
    rw [Nat.cast_pow,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,one_sub_div rp.ne',div_pow]
  exact ((mul_le_mul_of_nonneg_right bhalf (Real.exp_pos _).le).trans low).trans (prob ▸ exact_hit)

/-- Full zero-tolerance simplex lower bound with the *exact binomial rate*;
n is arbitrary and no positivity assumption on the worst success
probability is needed. This is a strict partial result towards the growing
tolerance theorem, not a complete proof of the companion theorem. -/
theorem zero_failure_exact_rate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {h n r : ℕ} (hh : 0 < h)
    (hel : Vale.RestrictedHelly E h) (hr : 2 ≤ r) :
    (1-Real.exp (-(r:ℝ)*((1/2:ℝ)*Real.exp (-zeroRate r n/(h:ℝ)))))^h ≤
      1-Vale.windowWorst E r 0 n := by
  refine simplex_from_marginal E ne hh hel (by omega) _ (by positivity) ?_
  intro c
  simpa using zero_marginal_binomial (n:=n) hh hr c

/-- Bernoulli relative entropy written with Lean's totalized log only
inside products whose vanishing factor enforces the 0 log 0 convention. -/
noncomputable def bernoulliKL (u v : ℝ) : ℝ :=
  u*Real.log (u/v) + (1-u)*Real.log ((1-u)/(1-v))

/-- Elementary chi-square domination, including u=0 or u=1. -/
theorem bernoulliKL_le_chisq {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 < v) (hv1 : v < 1) :
    bernoulliKL u v ≤ (u-v)^2/(v*(1-v)) := by
  have hT : u*Real.log (u/v) ≤ u*(u/v-1) := by
    rcases hu.eq_or_lt with rfl | hup
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hup hv)) hup.le
  have hF : (1-u)*Real.log ((1-u)/(1-v)) ≤ (1-u)*((1-u)/(1-v)-1) := by
    by_cases h : u=1
    · simp [h]
    · have hu' := lt_of_le_of_ne hu1 h
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos
        (sub_pos.mpr hu') (sub_pos.mpr hv1))) (sub_nonneg.mpr hu1)
  calc
    bernoulliKL u v ≤ u*(u/v-1)+(1-u)*((1-u)/(1-v)-1) := add_le_add hT hF
    _ = _ := by field_simp [hv.ne', (sub_pos.mpr hv1).ne']; ring

noncomputable def binMass (N z : ℕ) (p : ℝ) : ℝ :=
  (N.choose z : ℝ) * p^z * (1-p)^(N-z)

theorem log_binMass {N z : ℕ} (h : z ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Real.log (binMass N z p) = Real.log (N.choose z : ℝ) +
      (z : ℝ)*Real.log p + ((N-z : ℕ):ℝ)*Real.log (1-p) := by
  have nc : 0 < (N.choose z : ℝ) := by exact_mod_cast Nat.choose_pos h
  have pp : 0 < 1-p := sub_pos.mpr hp1
  rw [binMass, Real.log_mul (mul_pos nc (pow_pos hp _)).ne' (pow_pos pp _).ne',
    Real.log_mul nc.ne' (pow_pos hp _).ne', Real.log_pow, Real.log_pow]

/-- Exact exponential-tilt likelihood identity for a binomial law tilted
to mean k. This is the algebra in Lemma One Vertex; it is valid for all
z≤N including z=0. No asymptotic expansions. -/
theorem binomial_tilt_log {N k z : ℕ} (hk : 0 < k) (hkN : k < N) (hz : z ≤ N)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let q := (k:ℝ)/N
    Real.log (binMass N z p) - Real.log (binMass N z q) =
      -(N:ℝ)*bernoulliKL q p - ((k:ℝ)-z) * Real.log (p*(1-q)/(q*(1-p))) := by
  let q := (k:ℝ)/N
  have hn : 0 < (N:ℝ) := by exact_mod_cast (hk.trans hkN)
  have qpos : 0 < q := div_pos (by exact_mod_cast hk) hn
  have qlt : q < 1 := (div_lt_iff₀ hn).mpr (by simpa using (show (k:ℝ)<N by exact_mod_cast hkN))
  have Nq : (N:ℝ)*q = (k:ℝ) := by dsimp [q]; field_simp
  change Real.log (binMass N z p) - Real.log (binMass N z q) =
    -(N:ℝ)*bernoulliKL q p - ((k:ℝ)-z) * Real.log (p*(1-q)/(q*(1-p)))
  generalize hqq : q = q' at Nq qpos qlt ⊢
  rw [log_binMass hz hp hp1, log_binMass hz qpos qlt,
    bernoulliKL,Real.log_div qpos.ne' hp.ne',
    Real.log_div (sub_pos.mpr qlt).ne' (sub_pos.mpr hp1).ne',
    Real.log_div (mul_pos hp (sub_pos.mpr qlt)).ne' (mul_pos qpos (sub_pos.mpr hp1)).ne',
    Real.log_mul hp.ne' (sub_pos.mpr qlt).ne', Real.log_mul qpos.ne' (sub_pos.mpr hp1).ne',
    Nat.cast_sub hz]
  rw [← Nq]
  ring

/-- Exact equality of the manuscript's rate formula to n times the
Bernoulli relative entropy, including zero tolerance. -/
theorem rate_bernoulliKL {n r t : ℕ} (hn : 0 < n) (hr : 2 ≤ r) :
    Vale.Companion.rate n r t =
      (n:ℝ)*bernoulliKL ((t:ℝ)/n) (1/(r:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have nr : (n:ℝ)-(n:ℝ)/r ≠ 0 := by
    rw [sub_ne_zero]
    intro eq
    have H := (eq_div_iff rp.ne').mp eq
    nlinarith [mul_pos np (show (0:ℝ) < (r:ℝ)-1 by linarith)]
  have hq : 1-(1/(r:ℝ)) ≠ 0 := by
    have one : (1:ℝ)/r ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
    linarith
  have rat1 : ((t:ℝ)/n)/(1/(r:ℝ)) = (t:ℝ)/((n:ℝ)/r) := by
    field_simp
  have rat2 : (1-(t:ℝ)/n)/(1-1/(r:ℝ)) = ((n:ℝ)-t)/((n:ℝ)-(n:ℝ)/r) := by
    field_simp
  have m1 : (n:ℝ)*((t:ℝ)/n) = t := by field_simp
  have m2 : (n:ℝ)*(1-(t:ℝ)/n) = (n:ℝ)-t := by field_simp
  unfold Vale.Companion.rate Vale.Companion.mean bernoulliKL
  dsimp
  rw [rat1,rat2,mul_add,← mul_assoc,m1,← mul_assoc,m2]

/-- t=0 specialization of the shared companion rate definition,
with no numerical approximations. -/
theorem rate_zero_exact {n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r) :
    Vale.Companion.rate n r 0 = zeroRate r n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have one : (1:ℝ)/r ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
  have bpos : 0 < 1-1/(r:ℝ) := by linarith
  rw [rate_bernoulliKL hn hr]
  unfold bernoulliKL zeroRate
  simp only [Nat.cast_zero,zero_div,zero_mul,sub_zero,zero_add,one_mul]
  rw [← inv_eq_one_div, Real.log_inv]
  ring

/-- Same lower bound directly in terms of the exact shared target rate.
All quantifiers on E,h,n,r retained, unlike fixed-window estimates. -/
theorem companion_zero_exact_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (ne : E.Nonempty) {h n r : ℕ} (hh : 0 < h) (hn : 0 < n)
    (hel : Vale.RestrictedHelly E h) (hr : 2 ≤ r) :
    (1-Real.exp (-(1/2:ℝ)*Vale.Companion.R h n r 0))^h ≤
      1-Vale.windowWorst E r 0 n := by
  have H := zero_failure_exact_rate E ne hh (n:=n) hel hr
  unfold Vale.Companion.R
  rw [rate_zero_exact hn hr]
  rw [show -(1/2:ℝ)*((r:ℝ)*Real.exp (-zeroRate r n/(h:ℝ))) =
      -(r:ℝ)*((1/2:ℝ)*Real.exp (-zeroRate r n/(h:ℝ))) by ring]
  exact H

/-- The precise crossover in the upper bound. A rate-polynomial additive
failure bound and rate-polynomial block cost in the overlapping regime
give a single bound of order min(R,R^h). This theorem is a deterministic
implication, not a proof of either required statistical bound. -/
theorem upper_log_min {h : ℕ} (hh : 0 < h) {R A K p : ℝ}
    (hR : 0 < R) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (small : K*((1/A)^h) ≤ 1/2) (tail : 1-p ≤ K*R^h)
    (block : 1/A ≤ R → 0 < p ∧ -Real.log p ≤ K*R) :
    0 < p ∧ -Real.log p ≤ max (2*K) (K*A^(h-1)) * min R (R^h) := by
  have Apos : 0 < A := zero_lt_one.trans_le hA
  have Ainv : 0 < 1/A := one_div_pos.mpr Apos
  have Ainv1 : 1/A ≤ 1 := (div_le_iff₀ Apos).mpr (by linarith)
  have mx : 0 ≤ max (2*K) (K*A^(h-1)) := by positivity
  by_cases b : 1/A ≤ R
  · obtain ⟨pp,bound⟩ := block b
    have AR : 1 ≤ A*R := by
      have := (div_le_iff₀ Apos).mp b
      linarith
    have powAR : 1 ≤ (A*R)^(h-1) := one_le_pow₀ AR
    have powA : 1 ≤ A^(h-1) := one_le_pow₀ hA
    have Rle : R ≤ A^(h-1)*R^h := by
      calc
        R = R*1 := by ring
        _ ≤ R*(A*R)^(h-1) := mul_le_mul_of_nonneg_left powAR hR.le
        _ = _ := by
          have hp : R^h = R^(h-1)*R := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hh)]
          rw [hp,mul_pow]
          ring
    refine ⟨pp,bound.trans ?_⟩
    rw [mul_min_of_nonneg _ _ mx]
    apply le_min
    · calc
        K*R ≤ (K*A^(h-1))*R := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hK powA) hR.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
    · calc
        K*R ≤ K*(A^(h-1)*R^h) := mul_le_mul_of_nonneg_left Rle hK
        _ = (K*A^(h-1))*R^h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR.le _)
  · have Rsmall : R ≤ 1/A := le_of_not_ge b
    have R1 : R ≤ 1 := Rsmall.trans Ainv1
    have Kpow : K*R^h ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le Rsmall _) hK).trans small
    obtain ⟨pp,bound⟩ := Vale.WindowLog.small_failure (mul_nonneg hK (pow_nonneg hR.le _)) tail Kpow
    refine ⟨pp,bound.trans ?_⟩
    have nmin : min R (R^h) = R^h := min_eq_right
      (by simpa using pow_le_pow_of_le_one hR.le R1 (Nat.one_le_of_lt hh))
    rw [nmin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR.le _)

end Vale.CompanionLarge
