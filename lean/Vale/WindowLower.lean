import Vale.Witness
import Vale.WindowTargets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite occupancy bounds for the lower side of the transition window.
The random objects are the actual words of independent uniform colours. -/
namespace Vale.WindowLower

open Finset
open scoped BigOperators

def occ {N r : ℕ} (w : Fin N → Fin r) (c : Fin r) : ℕ :=
  (univ.filter (fun j => w j = c)).card

def shortSite (N r k : ℕ) : Finset (Fin N → Fin r) :=
  univ.filter (fun w => ∃ c, occ w c ≤ k)

/-- The finite product of shortage probabilities is realized by a set of
actual failing words on one input.  Independence is exact even after
reindexing the labelled copies of each site by a single initial segment. -/
theorem siteProduct_le_worst {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h s t n : ℕ} (E : Set V) (hh : 0 < h)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h)
    (N k : Fin h → ℕ) (hn : ∑ i, N i = n) (ht : ∑ i, k i ≤ t)
    (bad : (Fin n → ↥E) → Finset (Fin n → Fin (s+1)))
    (fails : ∀ P c, c ∈ bad P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
       ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ c j = a ∧ (P j).val = y})
    (p : ℝ)
    (worst : IsGreatest {q : ℝ | ∃ P, q = ((bad P).card : ℝ) / (s+1 : ℕ)^n} (1-p)) :
    (∏ i, ((shortSite (N i) (s+1) (k i)).card : ℝ) / (s+1 : ℕ)^(N i)) ≤ 1-p := by
  classical
  obtain ⟨C,z,hc,miss,hz,other,_⟩ := Vale.witnessSites E hh helly
  let J := (i : Fin h) × Fin (N i)
  let e : J ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [J] using hn)
  let site (j : Fin n) := (e.symm j).1
  let P (j : Fin n) : ↥E := ⟨z (site j), hz _⟩
  let word (u : (i : Fin h) → Fin (N i) → Fin (s+1)) (j : Fin n) :=
    u (site j) (e.symm j).2
  have word_site (u) (i) (a : Fin (N i)) : word u (e ⟨i,a⟩) = u i a := by
    exact congrArg (fun v : J => u v.1 v.2) (e.symm_apply_apply ⟨i,a⟩)
  have inj : Function.Injective word := by
    intro u v huv
    funext i a
    simpa only [word_site] using congrFun huv (e ⟨i,a⟩)
  have counts (u) (i : Fin h) (c : Fin (s+1)) :
      (univ.filter (fun j => site j = i ∧ word u j = c)).card = occ (u i) c := by
    let f (a : Fin (N i)) := e ⟨i,a⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hh := e.injective hab
      exact Sigma.mk.inj_iff.mp hh |>.2 |> eq_of_heq
    have eqs : univ.filter (fun j => site j = i ∧ word u j = c) =
        (univ.filter (fun a => u i a = c)).image f := by
      ext j
      obtain ⟨⟨l,a⟩, rfl⟩ := e.surjective j
      constructor
      · intro hj
        obtain ⟨_, he, he'⟩ := mem_filter.mp hj
        have : l = i := by simpa [site] using he
        subst l
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, (word_site u i a) ▸ he'⟩, rfl⟩
      · intro hj
        obtain ⟨b,hb,he⟩ := mem_image.mp hj
        rw [← he]
        exact mem_filter.mpr ⟨mem_univ _, by simp [site,f], (word_site u i b).trans (mem_filter.mp hb).2⟩
    rw [eqs,card_image_of_injective _ hf,occ]
  let B := Fintype.piFinset (fun i => shortSite (N i) (s+1) (k i))
  have incl : B.image word ⊆ bad P := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    apply (fails P _).mpr
    obtain ⟨⟨D,eq,hD⟩,_⟩ := Vale.witnessDepth E C z hc miss hz other site (word u)
    refine ⟨D, eq.le.trans ((sum_le_sum ?_).trans ht), hD⟩
    intro i _
    have hmem : u i ∈ shortSite (N i) (s+1) (k i) := (Fintype.mem_piFinset.mp hu) i
    obtain ⟨c, hlow⟩ := (mem_filter.mp hmem).2
    exact (inf'_le _ (mem_univ c)).trans ((counts u i c).le.trans hlow)
  have size := card_le_card incl
  rw [card_image_of_injective _ inj,Fintype.card_piFinset] at size
  apply le_trans _ (worst.2 (show ((bad P).card : ℝ) / (s+1 : ℕ)^n ∈ _ from ⟨P,rfl⟩))
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hn, ← Nat.cast_prod]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

/-- Exact uniform average, with no ambient probability space or measure
normalization assumptions. -/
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

private theorem occ_cons {n r : ℕ} (a c : Fin r) (w : Fin n → Fin r) :
    occ (Fin.cons a w) c = occ w c + (if a = c then 1 else 0) := by
  unfold occ
  have he {N : ℕ} (v : Fin N → Fin r) : (univ.filter (fun j => v j = c)).card =
      ∑ j, (if v j = c then 1 else 0 : ℕ) := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) (fun j => v j = c) univ)
  rw [he,he]
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

private theorem prod_first_order {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a d : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) :
    (∏ i ∈ S, a i) + (∑ i ∈ S, d i * ∏ j ∈ S.erase i, a j) ≤ ∏ i ∈ S, (a i + d i) := by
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
    rw [rest,add_mul]
    have base : (∏ i ∈ S, a i) ≤ ∏ i ∈ S, (a i + d i) :=
      prod_le_prod₀ (fun i _ => ha i) (fun i _ => le_add_of_nonneg_right (hd i))
    linarith only [mul_le_mul_of_nonneg_left ih (ha x), mul_le_mul_of_nonneg_left base (hd x)]

/-- A single one-hot draw has negatively dependent multiplicative moments,
including coordinates with vanishing initial value. -/
private theorem oneHot {r : ℕ} (hr : 0 < r) (a d : Fin r → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) :
    (∑ c, ∏ i, (a i + if c = i then d i else 0)) / r ≤ ∏ i, (a i + d i / r) := by
  classical
  have rp : (0 : ℝ) < r := by exact_mod_cast hr
  have term (c : Fin r) : (∏ i, (a i + if c = i then d i else 0)) =
      (∏ i, a i) + d c * ∏ i ∈ univ.erase c, a i := by
    rw [← mul_prod_erase _ _ (mem_univ c), if_pos rfl, add_mul]
    have he : (∏ i ∈ univ.erase c, (a i + if c = i then d i else 0)) =
        ∏ i ∈ univ.erase c, a i := by
      apply prod_congr rfl
      intro i hi
      rw [if_neg (mem_erase.mp hi).1.symm,add_zero]
    rw [he, mul_prod_erase _ _ (mem_univ c)]
  simp_rw [term]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ rp.ne', sum_divR]
  convert prod_first_order univ a (fun i => d i / r) ha (fun i => div_nonneg (hd i) rp.le) using 1
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem avg_mono {n r : ℕ} {F G : (Fin n → Fin r) → ℝ} (H : ∀ w, F w ≤ G w) :
    avg F ≤ avg G := div_le_div_of_nonneg_right (sum_le_sum fun w _ => H w) (by positivity)

private theorem avg_nonneg {n r : ℕ} {F : (Fin n → Fin r) → ℝ} (H : ∀ w, 0 ≤ F w) :
    0 ≤ avg F := div_nonneg (sum_nonneg fun w _ => H w) (by positivity)

private theorem avg_zero {r : ℕ} (F : (Fin 0 → Fin r) → ℝ) : avg F = F Fin.elim0 := by
  classical
  simpa only [avg,pow_zero,div_one,Fintype.sum_unique] using congrArg F (Subsingleton.elim default Fin.elim0)

/-- Multinomial occupancies satisfy the negative upper-orthant inequality
in the stronger form of arbitrary nonnegative increasing coordinate
functions. The induction is on the number of independent draws: conditional
on the new colour the induction hypothesis still applies, and the one-hot
inequality reassembles the marginals. -/
theorem occupancy_neg_prod {r : ℕ} (hr : 0 < r) (n : ℕ)
    (f : Fin r → ℕ → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hm : ∀ i, Monotone (f i)) :
    avg (fun w : Fin n → Fin r => ∏ i, f i (occ w i)) ≤
    ∏ i, avg (fun w : Fin n → Fin r => f i (occ w i)) := by
  classical
  induction n generalizing f with
  | zero => simp only [avg_zero, le_refl]
  | succ n ih =>
    let a (i : Fin r) := avg (fun w : Fin n → Fin r => f i (occ w i))
    let b (i : Fin r) := avg (fun w : Fin n → Fin r => f i (occ w i + 1))
    let d (i : Fin r) := b i - a i
    have rp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have ha (i) : 0 ≤ a i := avg_nonneg (fun _ => hf _ _)
    have hd (i) : 0 ≤ d i := sub_nonneg.mpr (avg_mono (fun w => hm i (Nat.le_succ _)))
    let f' (c i : Fin r) (x : ℕ) := f i (x + (if c = i then 1 else 0))
    have split (c i : Fin r) : avg (fun w : Fin n → Fin r => f' c i (occ w i)) =
        a i + (if c = i then d i else 0) := by
      by_cases h : c = i <;> simp [f',h,d,a,b]
    have marginal (i : Fin r) : avg (fun w : Fin (n+1) → Fin r => f i (occ w i)) =
        a i + d i / r := by
      rw [avg_cons]
      simp_rw [occ_cons]
      change (∑ c, avg (fun w : Fin n → Fin r => f' c i (occ w i))) / r = _
      simp_rw [split]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ rp.ne']
      simp
    simp_rw [marginal]
    rw [avg_cons]
    simp_rw [occ_cons]
    apply le_trans _ (oneHot hr a d ha hd)
    apply div_le_div_of_nonneg_right _ rp.le
    apply sum_le_sum
    intro c _
    have bound := ih (f' c) (fun i x => hf _ _) (fun i x y hxy => hm i (Nat.add_le_add_right hxy _))
    simpa only [split] using bound

/-- Fixed-colour shortage probability on an actual site. -/
noncomputable def marginalLow {r : ℕ} (n k : ℕ) (c : Fin r) : ℝ :=
  avg (fun w : Fin n → Fin r => if occ w c ≤ k then 1 else 0)

private theorem avg_complement {n r : ℕ} (hr : 0 < r)
    (A : (Fin n → Fin r) → Prop) [DecidablePred A] :
    avg (fun w => if A w then 0 else 1) = 1 - avg (fun w => if A w then 1 else 0) := by
  classical
  have eq (w) : (if A w then (0:ℝ) else 1) = 1 - (if A w then 1 else 0) := by
    split <;> simp
  simp_rw [eq, avg, sum_sub_distrib]
  simp [sub_div, (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne']

/-- One-site all-colour shortage estimate. No independence between colours
is assumed. The marginal bound is in terms of the same finite colouring
space as the final result. -/
theorem siteShortage {n r k : ℕ} (hr : 0 < r) (q : ℝ)
    (hq : ∀ c : Fin r, q ≤ marginalLow n k c) :
    1 - Real.exp (-(r*q)) ≤ ((shortSite n r k).card : ℝ)/(r:ℝ)^n := by
  classical
  let f (_c : Fin r) (v : ℕ) : ℝ := if k < v then 1 else 0
  have hf (c v) : 0 ≤ f c v := by dsimp [f]; split <;> norm_num
  have hm (c) : Monotone (f c) := by
    intro x y le
    by_cases h : k < x
    · simp [f,h,h.trans_le le]
    · exact (by simpa [f,h] using hf c y)
  have ort := occupancy_neg_prod hr n f hf hm
  have hcomp (w : Fin n → Fin r) : (∏ c, f c (occ w c)) =
      (if (∃ c, occ w c ≤ k) then (0:ℝ) else 1) := by
    simp only [f,Fintype.prod_boole]
    by_cases h : ∃ c, occ w c ≤ k
    · simp [h,show ¬∀ c, k < occ w c by obtain ⟨c,hc⟩ := h; exact fun z => (z c).not_ge hc]
    · simp [h,show ∀ c, k < occ w c by intro c; exact lt_of_not_ge (fun hc => h ⟨c,hc⟩)]
  simp_rw [hcomp,avg_complement hr] at ort
  have turn (c : Fin r) : avg (fun w : Fin n → Fin r => f c (occ w c)) = 1 - marginalLow n k c := by
    rw [marginalLow,← avg_complement hr]
    congr 1
    funext w
    by_cases h : occ w c ≤ k <;> simp [f,h,not_lt.mpr,not_le.mp]
  have leExp : (∏ c, avg (fun w : Fin n → Fin r => f c (occ w c))) ≤ Real.exp (-(r*q)) := by
    calc
      _ ≤ ∏ _ : Fin r, Real.exp (-q) := by
        apply prod_le_prod₀ (fun i _ => avg_nonneg fun w => hf i _)
        intro i _
        rw [turn]
        exact (sub_le_sub_left (hq i) _).trans (Real.one_sub_le_exp_neg _)
      _ = _ := by simp [← Real.exp_nat_mul]
  have badMass : avg (fun w : Fin n → Fin r => if ∃ c, occ w c ≤ k then 1 else 0) =
      ((shortSite n r k).card : ℝ)/(r:ℝ)^n := by simp [avg,shortSite]
  rw [badMass] at ort
  linarith only [ort,leExp]

/-- Exact common-sum rounding of the nonnegative real site allotments;
each final integer differs from its target by at most one. -/
theorem roundSites {h n : ℕ} (x : Fin h → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = (n:ℝ)) :
    ∃ N : Fin h → ℕ, ∑ i, N i = n ∧ ∀ i, |(N i : ℝ)-x i| ≤ 1 := by
  classical
  let F (i : Fin h) := ⌊x i⌋₊
  have lb (i) : (F i : ℝ) ≤ x i := Nat.floor_le (hx i)
  have ub (i) : x i ≤ (F i : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have l : (∑ i, F i) ≤ n := by
    exact_mod_cast (sum_le_sum fun i (_ : i ∈ univ) => lb i).trans hsum.le
  have u : n ≤ (∑ i, F i) + h := by
    have b := hsum.ge.trans (sum_le_sum fun i (_ : i ∈ univ) => ub i)
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le] using b
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s:= (univ : Finset (Fin h)))
    (n:= n - ∑ i, F i) (by simpa using (show n - ∑ i, F i ≤ h by omega))
  refine ⟨fun i => F i + if i ∈ S then 1 else 0, ?_, ?_⟩
  · rw [sum_add_distrib]
    simpa [hS,Nat.add_sub_of_le l]
  · intro i
    by_cases hi : i ∈ S
    · simp only [hi,if_true,Nat.cast_add,Nat.cast_one,abs_le]; constructor <;> linarith [lb i,ub i]
    · simp only [hi,if_false,add_zero,abs_le]; constructor <;> linarith [lb i,ub i]

/-- Exact number of labelled words with exactly k hits of a fixed colour.
Partition by the set of k positions occupied by that colour. -/
theorem exactHitsCard {n r : ℕ} (k : ℕ) (c : Fin r) :
    (univ.filter (fun w : Fin n → Fin r => occ w c = k)).card =
      n.choose k * (r-1)^(n-k) := by
  classical
  let tr (w : Fin n → Fin r) := univ.filter (fun j => w j = c)
  let A (S : Finset (Fin n)) := Fintype.piFinset
    (fun j => if j ∈ S then {c} else univ.erase c)
  have matchS (S) (w : Fin n → Fin r) : w ∈ A S ↔ tr w = S := by
    constructor
    · intro hw
      ext j
      have z := Fintype.mem_piFinset.mp hw j
      by_cases hj : j ∈ S
      · simpa [A,tr,hj] using (show w j = c by simpa [hj] using z)
      · simpa [A,tr,hj] using (show w j ≠ c by simpa [hj] using z)
    · intro hw
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ S
      · have good : i ∈ tr w := hw ▸ hi
        simp [hi,(mem_filter.mp good).2]
      · have nz : w i ≠ c := fun e => hi (hw ▸ (show i ∈ tr w from mem_filter.mpr ⟨mem_univ _,e⟩))
        simp [hi,nz]
  let subsets := (univ : Finset (Fin n)).powersetCard k
  have union : univ.filter (fun w : Fin n → Fin r => occ w c = k) = subsets.biUnion A := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, matchS]
    constructor
    · intro he
      exact ⟨tr w, mem_powersetCard.mpr ⟨subset_univ _,he⟩,rfl⟩
    · rintro ⟨S,hS,rfl⟩
      exact (mem_powersetCard.mp hS).2
  have dis : (↑subsets : Set (Finset (Fin n))).PairwiseDisjoint A := by
    intro S _ T _ ne
    apply disjoint_left.mpr
    intro w hs ht
    exact ne (((matchS S w).mp hs).symm.trans ((matchS T w).mp ht))
  have cc (S) (hS : S ∈ subsets) : (A S).card = (r-1)^(n-k) := by
    dsimp only [A]
    rw [Fintype.card_piFinset]
    have f (j : Fin n) : (if j ∈ S then ({c} : Finset (Fin r)) else univ.erase c).card =
        (if j ∈ Sᶜ then r-1 else 1) := by
      by_cases h : j ∈ S <;> simp [h,card_erase_of_mem]
    simp_rw [f]
    rw [Fintype.prod_ite_mem]
    simp [card_compl,(mem_powersetCard.mp hS).2]
  rw [union,card_biUnion dis,sum_congr rfl cc,sum_const,smul_eq_mul]
  simp [subsets,card_powersetCard]

/-- A single binomial point mass gives a rigorous lower bound for the
marginal shortage. -/
theorem exactHits_le_low {n r : ℕ} (k : ℕ) (c : Fin r) :
    ((n.choose k * (r-1)^(n-k) : ℕ):ℝ)/(r:ℝ)^n ≤ marginalLow n k c := by
  rw [← exactHitsCard k c]
  simp only [marginalLow,avg,sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card (show univ.filter (fun w : Fin n → Fin r => occ w c = k) ⊆
    univ.filter (fun w : Fin n → Fin r => occ w c ≤ k) from
    fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.le⟩))

/-- Uniformly through n=r², sampling without Poissonization loses only
a fixed exponential factor in the zero-hit probability. -/
theorem zeroHitLower {r N : ℕ} (hr : 2 ≤ r) (hN : N ≤ r^2) :
    Real.exp (-((N:ℝ)/r)-2) ≤ (1-1/(r:ℝ))^N := by
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  have r1 : (0:ℝ) < (r:ℝ)-1 := by linarith
  have NN : (N:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast hN
  let b := 1-1/(r:ℝ)
  have bp : 0 < b := by dsimp [b]; rw [one_sub_div rp.ne']; positivity
  have pr : 1-b⁻¹ = -1/((r:ℝ)-1) := by
    dsimp [b]; rw [one_sub_div rp.ne']; field_simp; ring
  have hb := Real.one_sub_inv_le_log_of_pos bp
  rw [pr] at hb
  have quad : (N:ℝ) ≤ 2 * r * (r-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr r2) rp.le]
  have corr : -((N:ℝ)/r)-2 ≤ N * (-1/((r:ℝ)-1)) := by
    field_simp [rp.ne',r1.ne']
    nlinarith only [quad]
  change _ ≤ b ^ N
  rw [← Real.exp_log (pow_pos bp N), Real.log_pow, Real.exp_le_exp]
  exact corr.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

/-- Fully finite lower tail at a site. The asymptotic regime appears
only in the elementary conditions r≥2, 2k≤N≤r². -/
theorem marginalLower {N r k : ℕ} (c : Fin r) (hr : 2 ≤ r) (hk : 2*k ≤ N) (hN : N ≤ r^2) :
    (((N:ℝ)/r/2)^k / (k.factorial:ℝ)) * Real.exp (-((N:ℝ)/r)-2) ≤ marginalLow N k c := by
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have kne : k ≤ N := by omega
  have powB : (0:ℝ) ≤ 1-1/(r:ℝ) := by rw [one_sub_div rp.ne']; exact div_nonneg (by linarith) rp.le
  have chooseLB : ((N:ℝ)/2)^k/(k.factorial:ℝ) ≤ N.choose k := by
    apply le_trans _ (Nat.pow_le_choose (α := ℝ) k N)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (show k ≤ N+1 by omega),Nat.cast_add,Nat.cast_one]
    linarith only [show (2:ℝ)*k ≤ N by exact_mod_cast hk]
  have scale : ((N:ℝ)/r/2)^k/(k.factorial:ℝ) ≤ (N.choose k:ℝ)/(r:ℝ)^k := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos rp _)]
    rw [← mul_pow]
    have eq1 : (N:ℝ)/r/2*r = (N:ℝ)/2 := by field_simp
    rw [eq1]
    exact (div_le_iff₀ (by positivity)).mp chooseLB
  have decay : Real.exp (-((N:ℝ)/r)-2) ≤ (1-1/(r:ℝ))^(N-k) :=
    (zeroHitLower hr hN).trans (pow_le_pow_of_le_one powB (by linarith [one_div_pos.mpr rp]) (Nat.sub_le _ _))
  refine (mul_le_mul scale decay (Real.exp_pos _).le (by positivity)).trans ?_
  apply le_trans _ (exactHits_le_low k c)
  push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
  rw [one_sub_div rp.ne', div_pow]
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le kne]

/-- Budget weights in units of expected occurrences of one colour. -/
noncomputable def targetMean (h t k : ℕ) (m : ℝ) : ℝ :=
  m/h + ((k:ℝ)-(t:ℝ)/h)*Real.log m

private theorem cancel_exponent (h t k : ℕ) (m : ℝ) (hm : 0 < m) :
    m^k * Real.exp (-targetMean h t k m-3) =
      m ^ ((t:ℝ)/h) * Real.exp (-m/h) * Real.exp (-3) := by
  rw [← Real.rpow_natCast m k, Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hm,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold targetMean
  ring

/-- Budget-sensitive analytic lower bound for a rounded site. -/
private theorem roundedMarginal {h t k N r : ℕ} (hh : 0 < h) (kr : k ≤ t) (hr : 2 ≤ r)
    (hN : N ≤ r^2) (m : ℝ) (hm : 0 < m) (size : (8:ℝ)*h*(t+1) ≤ m)
    (meanLo : m/(4*h) ≤ (N:ℝ)/r) (meanHi : (N:ℝ)/r ≤ targetMean h t k m+1)
    (i : Fin r) :
    Real.exp (-3) / ((8*(h:ℝ))^t * (t.factorial:ℝ)) *
      (m ^ ((t:ℝ)/h) * Real.exp (-m/h)) ≤ marginalLow N k i := by
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr hh
  have hp1 : (1:ℝ)≤h := by exact_mod_cast hh
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0 < r by omega)
  have rp1 : (1:ℝ)≤r := by exact_mod_cast (show 1 ≤ r by omega)
  have kR : (k:ℝ)≤t := by exact_mod_cast kr
  have meanN : (N:ℝ)/r ≤ N := div_le_self (Nat.cast_nonneg _) rp1
  have nk : 2*k ≤ N := by
    have aux : (2:ℝ)*t ≤ m/(4*h) := by rw [le_div_iff₀ (by positivity)]; nlinarith only [size, hp]
    exact_mod_cast (show (2:ℝ)*k ≤ N by linarith [meanLo,aux])
  have n8 : m/(8*h) ≤ (N:ℝ)/r/2 := by
    have eq : m/(8*h) = m/(4*h)/2 := by ring
    rw [eq]; linarith only [meanLo]
  have cPow := pow_le_pow_right₀ (show 1 ≤ 8*(h:ℝ) by linarith) kr
  have fac : (k.factorial:ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_le kr
  have scale : m^k / ((8*(h:ℝ))^t * (t.factorial:ℝ)) ≤ ((N:ℝ)/r/2)^k/(k.factorial:ℝ) := by
    calc
      _ ≤ m^k / ((8*(h:ℝ))^k * (k.factorial:ℝ)) :=
        div_le_div_of_nonneg_left (pow_nonneg hm.le _) (by positivity)
          (mul_le_mul cPow fac (by positivity) (by positivity))
      _ = (m/(8*h))^k / (k.factorial:ℝ) := by rw [div_pow,div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) n8 _) (by positivity)
  have dec : Real.exp (-targetMean h t k m -3) ≤ Real.exp (-((N:ℝ)/r)-2) :=
    Real.exp_le_exp.mpr (by linarith only [meanHi])
  have Z := (mul_le_mul scale dec (Real.exp_pos _).le (by positivity)).trans (marginalLower i hr nk hN)
  apply le_trans _ Z
  apply le_of_eq
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,cancel_exponent h t k m hm]
  ring

/-- Section 7 of the manuscript. The constants and the lower cutoff depend
only on h,t. Both quantifiers are outside the choice of the set E, sample
size or number of colours. Inputs and worst failure are the ordinary
convex-hull, finite-colouring events of Vale.Width. -/
theorem failureLower (h t : ℕ) (hh : 0 < h) :
    ∃ (m₀ c : ℝ), 0 < c ∧ ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
      (E : Set V)
      (_helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
        (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
        ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} h)
      (n r : ℕ) (_hr : 2 ≤ r) (m : ℝ) (_mDef : m = (n:ℝ)/r)
      (_large : m₀ ≤ m) (_cut : m ≤ r)
      (bad : (Fin n → ↥E) → Finset (Fin n → Fin r))
      (_fails : ∀ P w, w ∈ bad P ↔ ∃ D : Finset (Fin n), D.card ≤ t ∧
       ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ {y | ∃ j, j ∉ D ∧ w j = a ∧ (P j).val = y})
      (p : ℝ)
      (_worst : IsGreatest {q : ℝ | ∃ P, q = ((bad P).card : ℝ) / (r:ℝ)^n} (1-p)),
      (1 - Real.exp (-c*((r:ℝ)* m^((t:ℝ)/h)*Real.exp (-m/h))))^h ≤ 1-p := by
  classical
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr hh
  have hp1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have tp : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have ratio : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have sm := (tendsto_const_nhds (x := (t:ℝ))).mul ratio
  simp only [mul_zero] at sm
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (sm.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  let c := Real.exp (-3) / ((8*(h:ℝ))^t * (t.factorial:ℝ))
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨max M (8*(h:ℝ)*(t+1)), c, cp, ?_⟩
  intro V _ _ E hel n r hr m md large cut bad fails p worst
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let r := s+1
  have rp : (0:ℝ) < r := by dsimp [r]; positivity
  have rp1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have msize := (le_max_right M (8*(h:ℝ)*(t+1))).trans large
  have m1 : 1 ≤ m := by nlinarith only [msize,mul_nonneg hp.le tp,hp1]
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one m1
  have lg : 0 ≤ Real.log m := Real.log_nonneg m1
  have smM := hM m ((le_max_left _ _).trans large)
  change (t:ℝ)*(Real.log m/m) < 1/2 at smM
  have logsmall : (t:ℝ)*Real.log m ≤ m/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ mp] at smM
    linarith only [smM]
  let k (i : Fin h) := if i=⟨0,hh⟩ then t else 0
  have kt : ∑ i, k i = t := by simp [k]
  have kle (i) : k i ≤ t := by dsimp [k]; split <;> omega
  let u (i : Fin h) := targetMean h t (k i) m
  have lo (i) : m/(2*h) ≤ u i := by
    dsimp [u,targetMean]
    field_simp [hp.ne']
    nlinarith only [logsmall,mul_nonneg hp.le (mul_nonneg (Nat.cast_nonneg (k i)) lg)]
  have total : ∑ i, u i = m := by
    dsimp [u,targetMean]
    rw [sum_add_distrib,← sum_mul,sum_sub_distrib,← Nat.cast_sum,kt]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  have nreal : (r:ℝ)*m = n := by change m = (n:ℝ)/r at md; rw [md]; field_simp
  have nn : n ≤ r^2 := by
    exact_mod_cast (show (n:ℝ) ≤ (r:ℝ)^2 by rw [← nreal,pow_two]; exact mul_le_mul_of_nonneg_left cut rp.le)
  obtain ⟨N,hN,pinch⟩ := roundSites (fun i => (r:ℝ)*u i)
    (fun i => mul_nonneg rp.le ((by positivity : 0 ≤ m/(2*h)).trans (lo i)))
    (by rw [← mul_sum,total,nreal])
  have mrg (i : Fin h) (j : Fin r) : c*(m^((t:ℝ)/h)*Real.exp (-m/h)) ≤ marginalLow (N i) (k i) j := by
    have pair := abs_le.mp (pinch i)
    have adj : (u i - 1) ≤ (N i:ℝ)/r ∧ (N i:ℝ)/r ≤ u i + 1 := by
      constructor
      · rw [le_div_iff₀ rp]; nlinarith only [pair.1,rp1]
      · rw [div_le_iff₀ rp]; nlinarith only [pair.2,rp1]
    have A : m/(4*h) ≤ u i - 1 := by
      have hu := lo i
      have X : 1 ≤ m/(4*(h:ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [msize,hp,mul_nonneg hp.le tp]
      have eq1 : m/(2*h) = 2*(m/(4*h)) := by ring
      linarith only [hu,eq1,X]
    have NN : N i ≤ n := hN ▸ Finset.single_le_sum (fun z (_ : z ∈ univ) => Nat.zero_le (N z)) (mem_univ i)
    exact roundedMarginal hh (kle i) hr (NN.trans nn) m mp msize (A.trans adj.1) adj.2 j
  let R := (r:ℝ)*m^((t:ℝ)/h)*Real.exp (-m/h)
  have lb (i) : 1 - Real.exp (-c*R) ≤ ((shortSite (N i) r (k i)).card : ℝ)/(r:ℝ)^(N i) := by
    convert siteShortage (r:=r) (show 0 < r by dsimp [r]; omega) (c*(m^((t:ℝ)/h)*Real.exp (-m/h))) (mrg i) using 1
    change 1 - Real.exp (-c*((r:ℝ)*m^((t:ℝ)/h)*Real.exp (-m/h))) = 1 - Real.exp (-((r:ℝ)*(c*(m^((t:ℝ)/h)*Real.exp (-m/h)))))
    congr 2; ring
  have pos : 0 ≤ 1 - Real.exp (-c*R) := by
    rw [sub_nonneg,Real.exp_le_one_iff]; dsimp [R]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (by positivity)
  have prodLb := prod_le_prod₀ (s:= (univ:Finset (Fin h))) (fun _ _ => pos) (fun i _ => lb i)
  rw [prod_const,card_univ,Fintype.card_fin] at prodLb
  exact prodLb.trans (siteProduct_le_worst E hh hel N k hN kt.le bad fails p worst)

/-- Direct statement for the shared main-theorem definitions, without any
bad-word, probability, certificate or menu hypotheses beyond the exact
Helly number of the nonempty set. -/
theorem windowWorst_lower (h t : ℕ) (hh : 0 < h) :
    ∃ m₀ c : ℝ, 0 < m₀ ∧ 0 < c ∧
      ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V), E.Nonempty →
      Vale.RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n:ℝ)/r → (n:ℝ)/r ≤ r →
        (1-Real.exp (-c*Vale.windowRate h t r n))^h ≤ 1-Vale.windowWorst E r t n := by
  obtain ⟨M,c,hc,B⟩ := failureLower h t hh
  refine ⟨max 1 M,c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hc,?_⟩
  intro V _ _ E ne hel r n hr large cut
  exact B E hel n r hr _ rfl ((le_max_right 1 M).trans large) cut _ (Vale.windowBad_spec E r t n)
    _ (Vale.windowWorst_spec E ne r t n (by omega))

end Vale.WindowLower
