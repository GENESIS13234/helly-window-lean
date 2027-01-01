import Vale.WindowTargets
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Probability and budget calculations for the upper failure estimate.
Throughout, probabilities are ratios of finite word counts, not abstract
binomial laws.  No independence of different tests is assumed. -/
namespace Vale.WindowUpper
open Finset

def hits {n r : ℕ} (T : Finset (Fin n)) (a : Fin r) (w : Fin n → Fin r) : ℕ :=
  (T.filter (fun j => w j = a)).card

def deficient {n r : ℕ} (T : Finset (Fin n)) (a : Fin r) (k : ℕ) :
    Finset (Fin n → Fin r) := univ.filter (fun w => hits T a w ≤ k)

/-- Fraction of all r^n equiprobable labelled words. -/
noncomputable def mass {n r : ℕ} (S : Finset (Fin n → Fin r)) : ℝ :=
  (S.card : ℝ) / (r : ℝ)^n

/-- Exact probability generating function of the occupancy of one colour in
one fixed test. This includes repeated positions since it acts on labels. -/
theorem occupancyPGF {n r : ℕ} (T : Finset (Fin n)) (a : Fin r)
    (hr : 0 < r) (z : ℝ) :
    (∑ w : Fin n → Fin r, z ^ hits T a w) / (r : ℝ)^n =
      (1 - (1-z) / (r : ℝ)) ^ T.card := by
  classical
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let f (j : Fin n) (b : Fin r) : ℝ := if j ∈ T ∧ b = a then z else 1
  have row (w : Fin n → Fin r) : (∏ j, f j (w j)) = z^hits T a w := by
    have eq : (fun j => f j (w j)) =
        fun j => if j ∈ T.filter (w · = a) then z else 1 := by
      funext j; simp [f]
    rw [eq, prod_ite_mem]; simp [hits]
  have coord (j : Fin n) : (∑ b, f j b) = if j ∈ T then r-1+z else r := by
    by_cases hj : j ∈ T
    · rw [ite_eq_left hj, ← sum_erase_add _ _ (mem_univ a)]
      have eq : ∀ b ∈ (univ : Finset (Fin r)).erase a, f j b = 1 :=
        fun b hb => ite_eq_right (fun h => (mem_erase.mp hb).1 h.2)
      rw [sum_congr rfl eq]; simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.cast_sub hr, Nat.cast_one]; simp [f,hj]
    · simp [f,hj]
  rw [← (sum_congr rfl (fun w _ => row w)), ← Fintype.prod_sum f]
  simp_rw [coord]
  let u := 1 - (1-z) / (r : ℝ)
  have fac (j : Fin n) :
      (if j ∈ T then (r : ℝ)-1+z else r) = (r : ℝ)*(if j ∈ T then u else 1) := by
    by_cases hj : j ∈ T
    · simp only [ite_eq_left hj,u]; field_simp; ring
    · simp [hj]
  simp_rw [fac]
  rw [prod_mul_distrib, prod_ite_mem]
  simp only [prod_const, card_univ, Fintype.card_fin, univ_inter]
  change (r:ℝ)^n * u^T.card / (r:ℝ)^n = u^T.card
  field_simp

/-- A direct binomial lower-occupancy bound: no PMF assumption. Given
an upper bound M on the mean, the constant is exp(1), independent of k. -/
theorem occupancyTail {n r : ℕ} (T : Finset (Fin n)) (a : Fin r) (k : ℕ)
    (hr : 0 < r) (M : ℝ) (hM : 1 ≤ M) (mean : (T.card : ℝ)/r ≤ M) :
    mass (deficient T a k) ≤ M^k * Real.exp (1 - (T.card : ℝ)/r) := by
  classical
  have rp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have rone : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have Mp : 0 < M := by linarith
  let z := M⁻¹
  have zp : 0 < z := inv_pos.mpr Mp
  have zo : z ≤ 1 := inv_le_one_of_one_le₀ hM
  have lb : ((deficient T a k).card : ℝ) * z^k ≤ ∑ w : Fin n → Fin r, z^hits T a w := by
    calc
      _ = ∑ _w ∈ deficient T a k, z^k := by simp
      _ ≤ ∑ w ∈ deficient T a k, z^hits T a w := sum_le_sum fun w hw =>
        pow_le_pow_of_le_one zp.le zo (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have pgf := occupancyPGF T a hr z
  have tilt : mass (deficient T a k) * z^k ≤
      (1 - (1-z) / (r : ℝ)) ^ T.card := by
    rw [← pgf, mass, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right lb (by positivity)
  have base : 0 ≤ 1 - (1-z) / (r : ℝ) := by
    rw [sub_nonneg, div_le_one rp]; linarith
  have hExp : (1 - (1-z) / (r : ℝ)) ^ T.card ≤ Real.exp (1-(T.card : ℝ)/r) := by
    calc
      _ ≤ (Real.exp (-((1-z)/(r : ℝ))))^T.card :=
        pow_le_pow_left₀ base (Real.one_sub_le_exp_neg _) _
      _ = Real.exp ((T.card : ℝ) * (-((1-z)/r))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have adj : ((T.card : ℝ)/r) * z ≤ 1 := by
          change _ * M⁻¹ ≤ 1
          simpa only [z, mul_inv_cancel₀ Mp.ne'] using mul_le_mul_of_nonneg_right mean zp.le
        rw [show (T.card : ℝ) * (-((1-z)/r)) = ((T.card:ℝ)/r)*z - ((T.card:ℝ)/r) by ring]; linarith only [adj]
  have h := tilt.trans hExp
  change mass _ * M⁻¹ ^ k ≤ _ at h
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos Mp _)] at h
  simpa only [mul_comm] using h

/-- The textbook binomial lower tail, including when the test has size zero. -/
theorem binomialTail {n r : ℕ} (T : Finset (Fin n)) (a : Fin r) (k : ℕ)
    (hr : 0 < r) : mass (deficient T a k) ≤ Real.exp 1 *
       (1 + (T.card : ℝ)/r)^k * Real.exp (- (T.card : ℝ)/r) := by
  have bound := occupancyTail T a k hr (1 + (T.card : ℝ)/r)
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  convert bound using 1
  rw [sub_eq_add_neg, Real.exp_add, neg_div]
  ring

/-- The dyadic sum admits a uniform finite bound, including tiny c>0. -/
theorem dyadicSum (c : ℝ) (hc : 0 < c) (J : ℕ) :
    ∑ j ∈ range J, Real.exp (-c * (2:ℝ)^j) ≤ (1 - Real.exp (-c))⁻¹ := by
  have lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have non : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  calc
    _ ≤ ∑ j ∈ range J, (Real.exp (-c))^j := by
      apply sum_le_sum
      intro j _
      rw [← Real.exp_nat_mul, mul_comm (j:ℝ)]
      apply Real.exp_le_exp.mpr
      have he : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (show j < 2^j from Nat.lt_two_pow_self).le
      exact mul_le_mul_of_nonpos_left he (by linarith)
    _ ≤ ∑' j : ℕ, (Real.exp (-c))^j :=
      (summable_geometric_of_lt_one non lt).sum_le_tsum _ (fun _ _ => pow_nonneg non _)
    _ = _ := tsum_geometric_of_lt_one non lt

/-- Exact cancellation of the individual colour budget in the exponent.
The exponent t/h is a real exponent, not integer division. -/
theorem budgetCancellation (m h t : ℝ) (k : ℕ) (hm : 0 < m) (u : ℝ) :
    m^k * Real.exp (-(m*(1/h + ((k:ℝ)-t/h)*Real.log m/m)) - u) =
    m^(t/h) * Real.exp (-m/h) * Real.exp (-u) := by
  rw [← Real.rpow_natCast m k, Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hm,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Counting union bound. Tags may repeat and tests need not be independent. -/
theorem massBiUnion {n r : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Fin n → Fin r)) :
    mass (S.biUnion F) ≤ ∑ i ∈ S, mass (F i) := by
  classical
  simp only [mass, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)

theorem massMono {n r : ℕ} {A B : Finset (Fin n → Fin r)} (h : A ⊆ B) :
    mass A ≤ mass B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity)

/-- Uniform union bound over all colours, with the exact balanced exponent.
The slack u may be negative. -/
theorem testBound {n r : ℕ} (T : Finset (Fin n)) (k : ℕ)
    (hr : 0 < r) (m h t u : ℝ) (hm : 1 ≤ m)
    (cap : (T.card:ℝ)/r ≤ m)
    (low : m*(1/h + ((k:ℝ)-t/h)*Real.log m/m) + u ≤ (T.card:ℝ)/r) :
    mass (univ.biUnion (fun a : Fin r => deficient T a k)) ≤
      ((r:ℝ)*m^(t/h)*Real.exp (-m/h))*Real.exp 1*Real.exp (-u) := by
  have pos : 0 < m := by linarith
  have single (a : Fin r) : mass (deficient T a k) ≤
      (m^(t/h)*Real.exp (-m/h))*Real.exp 1*Real.exp (-u) := by
    refine (occupancyTail T a k hr m hm cap).trans ?_
    calc
      _ ≤ m^k * Real.exp (1 + (-(m*(1/h + ((k:ℝ)-t/h)*Real.log m/m)) - u)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg pos.le _)
        apply Real.exp_le_exp.mpr; linarith
      _ = _ := by
        rw [Real.exp_add, ← mul_assoc, mul_comm (m^k), mul_assoc (Real.exp 1),
          budgetCancellation m h t k pos u]; ring
  apply (massBiUnion _ _).trans
  calc
    _ ≤ ∑ _a : Fin r, (m^(t/h)*Real.exp (-m/h))*Real.exp 1*Real.exp (-u) :=
      sum_le_sum (fun a _ => single a)
    _ = _ := by simp; ring

abbrev Test (n : ℕ) := ℕ × Finset (Fin n)

def menuBad {n : ℕ} (r : ℕ) (S : Finset (Test n)) : Finset (Fin n → Fin r) :=
  S.biUnion (fun z => univ.biUnion (fun a => deficient z.2 a z.1))

theorem menuBound {n r C : ℕ} (S : Finset (Test n)) (hr : 0 < r)
    (m h t u : ℝ) (hm : 1 ≤ m) (count : S.card ≤ C)
    (cap : ∀ z ∈ S, (z.2.card:ℝ)/r ≤ m)
    (low : ∀ z ∈ S, m*(1/h + ((z.1:ℝ)-t/h)*Real.log m/m) + u ≤ (z.2.card:ℝ)/r) :
    mass (menuBad r S) ≤
      (C:ℝ) * (((r:ℝ)*m^(t/h)*Real.exp (-m/h))*Real.exp 1*Real.exp (-u)) := by
  apply (massBiUnion S (fun z => univ.biUnion (fun a : Fin r => deficient z.2 a z.1))).trans
  apply le_trans (sum_le_sum (s := S) (fun (z : Test n) hz => testBound z.2 z.1 hr m h t u hm (cap z hz) (low z hz)))
  simp only [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
  positivity

/-- Analytic endgame, including arbitrary many scales. The hypotheses are
deterministic menu sizes, masses, and coverage of deficient words. No
probability estimate on the sample, or on the tests, is an assumption. -/
theorem upperFromMenus {n r C J : ℕ} (bad : Finset (Fin n → Fin r))
    (finals : Finset (Test n)) (scale : ℕ → Finset (Test n))
    (hr : 0 < r) (m h t c : ℝ) (hm : 1 ≤ m) (mn : (n:ℝ)/r ≤ m) (hc : 0 < c)
    (countF : finals.card ≤ C) (countS : ∀ j < J, (scale j).card ≤ C)
    (lowF : ∀ z ∈ finals, m*(1/h + ((z.1:ℝ)-t/h)*Real.log m/m) + (-1) ≤ (z.2.card:ℝ)/r)
    (lowS : ∀ j < J, ∀ z ∈ scale j, m*(1/h + ((z.1:ℝ)-t/h)*Real.log m/m) +
      c*2^j ≤ (z.2.card:ℝ)/r)
    (cover : ∀ w ∈ bad, w ∈ menuBad r finals ∨ ∃ j < J, w ∈ menuBad r (scale j)) :
    mass bad ≤ ((C:ℝ)*Real.exp 1*(Real.exp 1+(1-Real.exp (-c))⁻¹)) *
      ((r:ℝ)*m^(t/h)*Real.exp (-m/h)) := by
  classical
  let R := (r:ℝ)*m^(t/h)*Real.exp (-m/h)
  let K := (C:ℝ)*R*Real.exp 1
  have hK : 0 ≤ K := by dsimp [K,R]; positivity
  have cap (z : Test n) : (z.2.card:ℝ)/r ≤ m := by
    apply le_trans _ mn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show z.2.card ≤ n from by simpa using z.2.card_le_univ)
  have bF : mass (menuBad r finals) ≤ K * Real.exp 1 := by
    convert menuBound finals hr m h t (-1) hm countF (fun z _ => cap z) lowF using 1
    simp only [neg_neg]; dsimp [K,R]; ring
  have bS (j : ℕ) (hj : j < J) : mass (menuBad r (scale j)) ≤ K * Real.exp (-c * 2^j) := by
    convert menuBound (scale j) hr m h t (c*2^j) hm (countS j hj) (fun z _ => cap z)
      (lowS j hj) using 1
    simp only [neg_mul]; dsimp [K,R]; ring
  let B := (range J).biUnion (fun j => menuBad r (scale j))
  have ub : mass B ≤ K*(1-Real.exp (-c))⁻¹ := by
    apply (massBiUnion _ _).trans
    apply le_trans (sum_le_sum (fun j hj => bS j (mem_range.mp hj)))
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (dyadicSum c hc J) hK
  have incl : bad ⊆ menuBad r finals ∪ B := by
    intro w hw
    rcases cover w hw with h | ⟨j,hj,h⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,h⟩)
  have uni : mass (menuBad r finals ∪ B) ≤ mass (menuBad r finals) + mass B := by
    simp only [mass, ← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)
  refine ((massMono incl).trans (uni.trans (add_le_add bF ub))).trans_eq ?_
  dsimp [K,R]; ring

/-- Distinct cap colours charge distinct deleted labels, including when the
caps themselves overlap. The coordinate budgets sum to exactly t. -/
theorem splitBudget {h n r t : ℕ} (hh : 0 < h) (T : Fin h → Finset (Fin n))
    (colour : Fin h → Fin r) (inj : Function.Injective colour)
    (w : Fin n → Fin r) (D : Finset (Fin n)) (lim : D.card ≤ t)
    (charge : ∀ i x, x ∈ T i → w x = colour i → x ∈ D) :
    ∃ k : Fin h → ℕ, ∑ i, k i = t ∧ ∀ i, hits (T i) (colour i) w ≤ k i := by
  classical
  let F (i) := (T i).filter (fun x => w x = colour i)
  have dis : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    exact ne (inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have inc : univ.biUnion F ⊆ D := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact charge i x (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have total : ∑ i, (F i).card ≤ t := by
    rw [← card_biUnion dis]; exact (card_le_card inc).trans lim
  let i₀ : Fin h := ⟨0,hh⟩
  refine ⟨fun i => (F i).card + if i=i₀ then t-∑ j, (F j).card else 0, ?_, ?_⟩
  · rw [sum_add_distrib]; simp; omega
  · intro i; exact Nat.le_add_right _ _

/-! A finite V-polytope has a finite H-presentation. We prove the needed
direction explicitly. Adjoining one ray to a homogeneous polyhedron is
one-dimensional Fourier--Motzkin elimination. No full-dimensionality,
closedness of E, or general position is involved. -/
section Geometry
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def conePts {ι : Type*} (A : Finset ι) (v : ι → V) : Set V :=
  {x | ∃ w : ι → ℝ, (∀ i ∈ A, 0 ≤ w i) ∧ ∑ i ∈ A, w i • v i = x}

private def homogeneous (S : Set V) : Prop :=
  ∃ F : Finset (Module.Dual ℝ V), ∀ x, x ∈ S ↔ ∀ q ∈ F, q x ≤ 0

private theorem homogeneousRay {S : Set V} (poly : homogeneous S) (v : V) :
    homogeneous {x | ∃ s : ℝ, 0 ≤ s ∧ x - s • v ∈ S} := by
  classical
  obtain ⟨F,hF⟩ := poly
  let Z := F.filter (fun q => q v ≤ 0)
  let P := F.filter (fun q => 0 < q v)
  let N := F.filter (fun q => q v < 0)
  let cross (qn : Module.Dual ℝ V × Module.Dual ℝ V) : Module.Dual ℝ V :=
    ((qn.1 v)⁻¹ : ℝ) • qn.1 - ((qn.2 v)⁻¹ : ℝ) • qn.2
  refine ⟨Z ∪ (P ×ˢ N).image cross, fun x => ?_⟩
  have ev (p q : Module.Dual ℝ V) : cross (p,q) x = (p x)/(p v) - (q x)/(q v) := by
    simp [cross, div_eq_inv_mul]
  constructor
  · rintro ⟨s,hs,mem⟩
    have leq (q) (hq : q ∈ F) : q x ≤ s * q v := by
      have h := (hF _).mp mem q hq
      simpa [sub_nonpos] using h
    intro q hq
    rcases mem_union.mp hq with hz | hp
    · exact (leq q (mem_filter.mp hz).1).trans (mul_nonpos_of_nonneg_of_nonpos hs (mem_filter.mp hz).2)
    · obtain ⟨⟨p,n⟩,hpn,rfl⟩ := mem_image.mp hp
      obtain ⟨hp,hn⟩ := mem_product.mp hpn
      rw [ev,sub_nonpos]
      exact ((div_le_iff₀ (mem_filter.mp hp).2).mpr (leq p (mem_filter.mp hp).1)).trans
        ((le_div_iff_of_neg (mem_filter.mp hn).2).mpr (leq n (mem_filter.mp hn).1))
  · intro cond
    let L := insert 0 (P.image (fun p => p x / p v))
    have hn : L.Nonempty := insert_nonempty _ _
    let s := L.max' hn
    have hs : 0 ≤ s := le_max' _ _ (mem_insert_self _ _)
    refine ⟨s,hs,(hF _).mpr ?_⟩
    intro q hq
    suffices h : q x ≤ s * q v by simpa [sub_nonpos] using h
    rcases lt_trichotomy (q v) 0 with hneg | eq | hpos
    · apply (le_div_iff_of_neg hneg).mp
      have biggest : s ∈ L := max'_mem _ _
      rcases mem_insert.mp biggest with heq | him
      · rw [heq,le_div_iff_of_neg hneg,zero_mul]
        exact cond q (mem_union_left _ (mem_filter.mpr ⟨hq,hneg.le⟩))
      · obtain ⟨p,hp,hval⟩ := mem_image.mp him
        rw [← hval]
        have bound := cond (cross (p,q)) (mem_union_right _ (mem_image.mpr
          ⟨(p,q),mem_product.mpr ⟨hp,mem_filter.mpr ⟨hq,hneg⟩⟩,rfl⟩))
        rwa [ev,sub_nonpos] at bound
    · rw [eq,mul_zero]
      exact cond q (mem_union_left _ (mem_filter.mpr ⟨hq,eq.le⟩))
    · apply (div_le_iff₀ hpos).mp
      have hqP : q ∈ P := mem_filter.mpr ⟨hq,hpos⟩
      exact le_max' L _ (mem_insert_of_mem (mem_image.mpr ⟨q,hqP,rfl⟩))

private theorem conePts_homogeneous {ι : Type*} (A : Finset ι) (v : ι → V)
    (origin : homogeneous ({0} : Set V)) : homogeneous (conePts A v) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have eq : conePts (∅ : Finset ι) v = {0} := by
      ext x
      constructor
      · rintro ⟨w,_,hw⟩; simpa [eq_comm] using hw
      · rintro (rfl : x = 0); exact ⟨fun _ => 0,by simp,by simp⟩
    rwa [eq]
  | @insert i A hi ih =>
    have eq : conePts (insert i A) v = {x | ∃ s : ℝ, 0 ≤ s ∧ x - s • v i ∈ conePts A v} := by
      ext x
      constructor
      · rintro ⟨w,hw,he⟩
        rw [sum_insert hi] at he
        refine ⟨w i,hw i (mem_insert_self _ _),w,fun j hj => hw j (mem_insert_of_mem hj),?_⟩
        rw [← he,add_sub_cancel_left]
      · rintro ⟨s,hs,w,hw,he⟩
        let w' (j : ι) := if j = i then s else w j
        have old (j) (hj : j ∈ A) : w' j = w j :=
          by simp [w',show j ≠ i from fun hh => hi (hh ▸ hj)]
        refine ⟨w',?_,?_⟩
        · intro j hj; rcases mem_insert.mp hj with rfl | hh
          · simpa [w'] using hs
          · rw [old j hh]; exact hw j hh
        · rw [sum_insert hi,show w' i = s by simp [w'],sum_congr rfl (fun j hj =>
            congrArg (fun z : ℝ => z • v j) (old j hj)),he,add_sub_cancel]
    rw [eq]; exact homogeneousRay ih (v i)
end Geometry

/-- Finite halfspace description of an arbitrary finite cloud. In particular
the empty and lower-dimensional hulls have the same representation. -/
theorem finiteHullHalfspaces {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (A : Finset V) :
    ∃ F : Finset (Module.Dual ℝ V × ℝ), ∀ x,
      x ∈ convexHull ℝ (A:Set V) ↔ ∀ q ∈ F, q.1 x ≤ q.2 := by
  classical
  let basis := Module.finBasis ℝ V
  let a : V × ℝ →ₗ[ℝ] V := LinearMap.fst ℝ V ℝ
  let b : V × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ V ℝ
  let e (i : Fin (Module.finrank ℝ V)) : Module.Dual ℝ (V × ℝ) := (basis.coord i).comp a
  let axes : Finset (Module.Dual ℝ (V × ℝ)) := insert b (univ.image e)
  have origin : homogeneous ({0} : Set (V × ℝ)) := by
    refine ⟨axes ∪ axes.image Neg.neg,fun x => ?_⟩
    constructor
    · rintro (rfl : x = 0); simp
    · intro all
      have vanish (q : Module.Dual ℝ (V × ℝ)) (hq : q ∈ axes) : q x = 0 := by
        have h₁ := all q (mem_union_left _ hq)
        have h₂ := all (-q) (mem_union_right _ (mem_image_of_mem Neg.neg hq))
        simp only [LinearMap.neg_apply,neg_nonpos] at h₂; exact le_antisymm h₁ h₂
      apply Prod.ext
      · apply basis.ext_elem; intro i
        have h := vanish (e i) (mem_insert_of_mem (mem_image_of_mem e (mem_univ i)))
        simpa [e,a] using h
      · exact vanish b (mem_insert_self _ _)
  obtain ⟨F,hF⟩ := conePts_homogeneous A (fun y => (y,(1:ℝ))) origin
  let ae : V →ₗ[ℝ] (V × ℝ) := LinearMap.inl ℝ V ℝ
  let flat (q : Module.Dual ℝ (V × ℝ)) : Module.Dual ℝ V × ℝ := (q.comp ae, -(q (0,1)))
  have hflat (x : V) (q : Module.Dual ℝ (V × ℝ)) :
      q (x,1) ≤ 0 ↔ (flat q).1 x ≤ (flat q).2 := by
    have hp : (x,(1:ℝ)) = ae x + (0,1) := by simp [ae]
    rw [hp,map_add]; change q (ae x) + q (0,1) ≤ 0 ↔ q (ae x) ≤ -q (0,1); constructor <;> intro hx <;> linarith
  refine ⟨F.image flat, fun x => ?_⟩
  have slice : x ∈ convexHull ℝ (A:Set V) ↔ (x,(1:ℝ)) ∈ conePts A (fun y => (y,(1:ℝ))) := by
    rw [Finset.mem_convexHull']
    constructor
    · rintro ⟨w,hw,weight,avg⟩
      refine ⟨w,hw,Prod.ext ?_ ?_⟩
      · change a (∑ y ∈ A, w y • (y,1)) = x; simpa [map_sum, a] using avg
      · change b (∑ y ∈ A, w y • (y,1)) = 1; simpa [map_sum,b] using weight
    · rintro ⟨w,hw,he⟩
      refine ⟨w,hw,?_,?_⟩
      · simpa only [map_sum,map_smul,LinearMap.snd_apply,smul_eq_mul,mul_one,b] using congrArg (fun z => b z) he
      · simpa only [map_sum,map_smul,LinearMap.fst_apply,a] using congrArg (fun z => a z) he
  rw [slice,hF]
  constructor
  · intro hall y hy; obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact (hflat x q).mp (hall q hq)
  · intro hall q hq; exact (hflat x q).mpr (hall _ (mem_image_of_mem flat hq))

/-- Full geometric reduction of an actual failed deletion to at most h
tagged affine caps. This simultaneously handles empty surviving colours,
repeated locations, and lower-dimensional surviving hulls. -/
theorem failureCaps {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {n r h : ℕ} (E : Set V)
    (helly : ∀ F : Finset (Set V), (∀ S ∈ F, Convex ℝ S) →
      (¬ ∃ x ∈ E, ∀ S ∈ F, x ∈ S) →
      ∃ G ⊆ F, G.card ≤ h ∧ ¬ ∃ x ∈ E, ∀ S ∈ G, x ∈ S)
    (P : Fin n → ↥E) (w : Fin n → Fin r) (D : Finset (Fin n))
    (failure : ¬ ∃ x ∈ E, ∀ a, x ∈ convexHull ℝ
      {y | ∃ j, j ∉ D ∧ w j = a ∧ (P j).val = y}) :
    ∃ S : Finset (Fin r × (Module.Dual ℝ V × ℝ)), S.card ≤ h ∧
      (∀ x ∈ E, ∃ z ∈ S, z.2.2 < z.2.1 x) ∧
      (∀ z ∈ S, ∀ j, w j = z.1 → z.2.2 < z.2.1 (P j).val → j ∈ D) := by
  classical
  let A (a : Fin r) := (univ.filter (fun j => j ∉ D ∧ w j = a)).image (fun j => (P j).val)
  have pts (a : Fin r) : (↑(A a) : Set V) = {y | ∃ j, j ∉ D ∧ w j = a ∧ (P j).val = y} := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,e⟩ := mem_image.mp hy
      exact ⟨j,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2,e⟩
    · rintro ⟨j,hj,hw,rfl⟩
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj,hw⟩)
  let F a := (finiteHullHalfspaces (A a)).choose
  have rep (a : Fin r) (x : V) := (finiteHullHalfspaces (A a)).choose_spec x
  let tags := univ.biUnion (fun a => (F a).image (Prod.mk a))
  let cell (z : Fin r × (Module.Dual ℝ V × ℝ)) := {x : V | z.2.1 x ≤ z.2.2}
  let fam := tags.image cell
  have tag_mem (a : Fin r) (q) (hq : q ∈ F a) : (a,q) ∈ tags :=
    mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem (Prod.mk a) hq⟩
  have convex (C) (hC : C ∈ fam) : Convex ℝ C := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hC
    exact convex_halfSpace_le z.2.1.isLinear z.2.2
  have miss : ¬ ∃ x ∈ E, ∀ C ∈ fam, x ∈ C := by
    rintro ⟨x,hx,hh⟩
    apply failure
    refine ⟨x,hx,fun a => ?_⟩
    rw [← pts a,rep]
    exact fun q hq => hh _ (mem_image_of_mem cell (tag_mem a q hq))
  obtain ⟨G,hG,few,obstruct⟩ := helly fam convex miss
  have lift (C : ↥G) : ∃ z ∈ tags, cell z = C.val := mem_image.mp (hG C.property)
  let pick (C : ↥G) := (lift C).choose
  let S := univ.image pick
  refine ⟨S,card_image_le.trans (by simpa using few),?_,?_⟩
  · intro x hx
    by_contra hn
    apply obstruct
    refine ⟨x,hx,fun C hC => ?_⟩
    let u : ↥G := ⟨C,hC⟩
    have he : cell (pick u) = C := (lift u).choose_spec.2
    rw [← he]
    change (pick u).2.1 x ≤ (pick u).2.2
    apply le_of_not_gt
    exact fun hhit => hn ⟨pick u,mem_image_of_mem pick (mem_univ u),hhit⟩
  · intro z hz j hw hcap
    obtain ⟨C,_,he⟩ := mem_image.mp hz
    have ht : z ∈ tags := he ▸ (lift C).choose_spec.1
    obtain ⟨a,_,hq0⟩ := mem_biUnion.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hq0
    by_contra hnd
    have hx : (P j).val ∈ convexHull ℝ (A a : Set V) := subset_convexHull ℝ _
      (mem_image_of_mem (fun j => (P j).val) (mem_filter.mpr ⟨mem_univ _,hnd,hw⟩))
    exact (not_lt_of_ge ((rep a _).mp hx q hq)) hcap

abbrev Cap (V : Type*) [AddCommGroup V] [Module ℝ V] := Module.Dual ℝ V × ℝ

noncomputable def capTrace {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Set V}
    {n : ℕ} (P : Fin n → ↥E) (q : Cap V) : Finset (Fin n) := by
  classical exact univ.filter (fun x => q.2 < q.1 (P x).val)

theorem mem_capTrace {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Set V}
    {n : ℕ} (P : Fin n → ↥E) (q : Cap V) (j : Fin n) :
    j ∈ capTrace P q ↔ q.2 < q.1 (P j).val := by classical simp [capTrace]

/-- Exact dichotomy for an actually failing word. Either a single colour
is deficient on the union of at most h caps, with mass at least 1/(h−1),
or there is a genuine ordered cap cover with h distinct colours and
prescribed budgets summing to t. No empty-colour exception is needed. -/
theorem failureDichotomy {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h n r t : ℕ} (E : Set V) (ne : E.Nonempty) (hh : 0 < h) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (w : Fin n → Fin r) (bad : WindowFail E t P w) :
    (∃ (a : Fin r) (U : Finset (Cap V)), 1 < h ∧ U.card ≤ h ∧
      n ≤ (h-1) * (U.biUnion (capTrace P)).card ∧ hits (U.biUnion (capTrace P)) a w ≤ t) ∨
    (∃ (Q : Fin h → Cap V) (col : Fin h → Fin r) (k : Fin h → ℕ),
      Function.Injective col ∧ (∑ i, k i = t) ∧
      (∀ x ∈ E, ∃ i, (Q i).2 < (Q i).1 x) ∧ ∀ i, hits (capTrace P (Q i)) (col i) w ≤ k i) := by
  classical
  obtain ⟨D,lim,fail⟩ := bad
  obtain ⟨S,sz,cover,charge⟩ := failureCaps E helly.1 P w D fail
  let colours := S.image Prod.fst
  have neS : S.Nonempty := by
    obtain ⟨x,hx⟩ := ne; obtain ⟨z,hz,_⟩ := cover x hx; exact ⟨z,hz⟩
  have neC : colours.Nonempty := neS.image Prod.fst
  have csize : colours.card ≤ S.card := card_image_le
  by_cases short : colours.card < h
  · left
    let sets (a : Fin r) := (S.filter (fun z => z.1 = a)).image Prod.snd
    let F (a : Fin r) := (sets a).biUnion (capTrace P)
    obtain ⟨a,ha,big⟩ := exists_max_image colours (fun a => (F a).card) neC
    have all : univ ⊆ colours.biUnion F := by
      intro j _
      obtain ⟨z,hz,hit⟩ := cover (P j).val (P j).property
      exact mem_biUnion.mpr ⟨z.1,mem_image_of_mem Prod.fst hz,
        mem_biUnion.mpr ⟨z.2,mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hz,rfl⟩),
          (mem_capTrace _ _ _).mpr hit⟩⟩
    have size := (card_le_card all).trans (card_biUnion_le_card_mul colours F (F a).card big)
    simp only [card_univ,Fintype.card_fin] at size
    have cpos := card_pos.mpr neC
    refine ⟨a,sets a,by omega,card_image_le.trans ((card_filter_le _ _).trans sz),
      size.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    refine (card_le_card ?_).trans lim
    intro j hj
    obtain ⟨hj,hw⟩ := mem_filter.mp hj
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact charge z (mem_filter.mp hz).1 j (hw.trans (mem_filter.mp hz).2.symm)
      ((mem_capTrace _ _ _).mp hit)
  · right
    have eq : S.card = h := by omega
    have inj : Set.InjOn Prod.fst (↑S : Set (Fin r × Cap V)) :=
      injOn_of_card_image_eq (show colours.card = S.card by omega)
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = h by simpa using eq)).symm
    let Q (i : Fin h) := (e i).val.2
    let col (i : Fin h) := (e i).val.1
    have ci : Function.Injective col := fun i j he => e.injective (Subtype.ext
      (inj (e i).property (e j).property he))
    obtain ⟨k,ks,kh⟩ := splitBudget hh (fun i => capTrace P (Q i)) col ci w D lim
      (fun i j hj hw => charge _ (e i).property j hw ((mem_capTrace _ _ _).mp hj))
    refine ⟨Q,col,k,ci,ks,?_,kh⟩
    intro x hx
    obtain ⟨z,hz,hit⟩ := cover x hx
    obtain ⟨i,hi⟩ := e.surjective (⟨z,hz⟩ : ↥S)
    exact ⟨i,by simpa [Q,hi] using hit⟩

noncomputable def bias (m : ℝ) (h t k : ℕ) : ℝ :=
  1/(h:ℝ) + ((k:ℝ)-(t:ℝ)/h)*Real.log m/m

/-- A balanced budget always gives weights summing to one. -/
theorem biasSum {h t : ℕ} (hh : 0 < h) (k : Fin h → ℕ) (total : ∑ i,k i = t) (m : ℝ) :
    ∑ i, bias m h t (k i) = 1 := by
  classical
  have hp : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  simp only [bias, div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, total]
  field_simp
  simp

/-- The sufficiently large m cutoff is chosen once for fixed h,t, uniformly
over every coordinate and every budget vector. -/
theorem biasEventually {h t : ℕ} (hh : 0 < h) (g : ℝ) (hg : 0 < g) :
    ∃ m₀ : ℝ, 1 < m₀ ∧ ∀ m ≥ m₀, ∀ k ≤ t,
      1/(2*(h:ℝ)) ≤ bias m h t k ∧ bias m h t k ≤ 1/(h:ℝ)+g := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have conv (k : ℕ) : Filter.Tendsto (fun m : ℝ => bias m h t k) Filter.atTop
      (nhds (1/(h:ℝ))) := by
    have conv' : Filter.Tendsto (fun m : ℝ => Real.log m/m) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero
    simpa [bias, mul_div_assoc] using
      (tendsto_const_nhds (x := (1/(h:ℝ)))).add
      (conv'.const_mul ((k:ℝ)-(t:ℝ)/h))
  have low : 1/(2*(h:ℝ)) < 1/(h:ℝ) :=
    one_div_lt_one_div_of_lt hp (by linarith)
  have eventually (k : ℕ) : ∀ᶠ m : ℝ in Filter.atTop,
      1/(2*(h:ℝ)) ≤ bias m h t k ∧ bias m h t k ≤ 1/(h:ℝ)+g := by
    filter_upwards [(conv k).eventually_const_lt low,
      (conv k).eventually_lt_const (show 1/(h:ℝ) < 1/h+g by linarith)] with m a b
    exact ⟨a.le,b.le⟩
  have ev : ∀ᶠ m : ℝ in Filter.atTop, ∀ k ∈ range (t+1),
      1/(2*(h:ℝ)) ≤ bias m h t k ∧ bias m h t k ≤ 1/(h:ℝ)+g :=
    (Filter.eventually_all_finset _).mpr fun k _ => eventually k
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max M 2,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_right _ _),?_⟩
  intro m hm k hk; exact hM m ((le_max_left _ _).trans hm) k (mem_range.mpr (by omega))

/-- The short-cover deterministic library needed only at ONE fixed error for
each h. Unlike a probability bound, its quantifiers range only over subsets,
finite affine cap families, and labelled point configurations. -/
def ShortLibraries : Prop :=
  ∀ h : ℕ, 0 < h → ∃ C : ℕ, ∃ g : ℝ, 0 < g ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      (E : Set V), E.Nonempty → RestrictedHelly E h → ∀ (n : ℕ), 0 < n →
      ∀ P : Fin n → ↥E, ∃ L : Finset (Finset (Fin n)), L.card ≤ C ∧
        (∀ X ∈ L, 1/(h:ℝ)+g ≤ (X.card:ℝ)/n) ∧
        ∀ U : Finset (Cap V), 1 < h → U.card ≤ h →
          n ≤ (h-1)*(U.biUnion (capTrace P)).card →
            ∃ X ∈ L, X ⊆ U.biUnion (capTrace P)

abbrev Budget (h t : ℕ) := {k : Fin h → Fin (t+1) // ∑ i,(k i).val = t}
noncomputable instance budgetFintype (h t : ℕ) : Fintype (Budget h t) :=
  Fintype.ofFinite _

/-- Finite all-word certificate usable both for a failure union bound and
for forcing success by blocks. The top active scale is at most m. -/
def HasWindowMenus {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Set V}
    {n : ℕ} (h t r C : ℕ) (c : ℝ) (P : Fin n → ↥E) : Prop :=
  let m := (n:ℝ)/r
  ∃ (J : ℕ) (finalMenu : Finset (Test n)) (layerMenu : ℕ → Finset (Test n)),
    (2:ℝ)^(J-1) ≤ m ∧ finalMenu.card ≤ C ∧ (∀ j < J, (layerMenu j).card ≤ C) ∧
    (∀ z ∈ finalMenu, z.1 ≤ t ∧ m*bias m h t z.1 - 1 ≤ (z.2.card:ℝ)/r) ∧
    (∀ j < J, ∀ z ∈ layerMenu j, z.1 ≤ t ∧ m*bias m h t z.1 + c*(2:ℝ)^j ≤ (z.2.card:ℝ)/r) ∧
    ∀ w ∈ windowBad E r t n P, w ∈ menuBad r finalMenu ∨ ∃ j < J, w ∈ menuBad r (layerMenu j)

/-- Uniform menu certificate for EVERY configuration, independent of colours. -/
theorem menusFromGeometry (tests : WindowTheorem3Target) (shortLib : ShortLibraries)
    (h t : ℕ) (hh : 0 < h) :
    ∃ (m₀ : ℝ) (A : ℕ) (c : ℝ), 1 < m₀ ∧ 0 < A ∧ 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n:ℝ)/r → ∀ P : Fin n → ↥E, HasWindowMenus h t r A c P := by
  classical
  obtain ⟨C,c,hc,test⟩ := tests h hh
  obtain ⟨D,g,hg,short⟩ := shortLib h hh
  obtain ⟨m₀,hm₀,weights⟩ := biasEventually (t:=t) hh g hg
  let A := Fintype.card (Budget h t)*C + D + 1
  refine ⟨m₀,A,c,hm₀,Nat.zero_lt_succ _,hc,?_⟩
  intro V _ _ _ E ne helly r n hr mn P
  have hrp : 0 < r := by omega
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hrp
  let m := (n:ℝ)/r
  have hm : 1 < m := hm₀.trans_le mn
  have mp : 0 < m := zero_lt_one.trans hm
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n=0 := by omega
    norm_num [m,hn0] at hm
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have eps : 0 < 1/m := one_div_pos.mpr mp
  have epslt : 1/m < 1 := (div_lt_one mp).mpr hm
  obtain ⟨L,Lsz,Lbig,Ldet⟩ := short V E ne helly n hn P
  let idx (k : Budget h t) (i : Fin h) : ℕ := (k.val i).val
  let b (k : Budget h t) (i : Fin h) := bias m h t (idx k i)
  have evs (k : Budget h t) (i) := weights m mn (idx k i) (Nat.le_of_lt_succ (k.val i).isLt)
  have cert (k : Budget h t) := test V E ne helly n hn P (b k) (1/m)
    (biasSum hh (idx k) k.property m) (fun i => (evs k i).1) eps epslt
  choose finals layers Fcnt Flow Scnt detect using cert
  let label (k : Budget h t) (z : Fin h × Finset (Fin n)) : Test n := (idx k z.1,z.2)
  let shortMenu := L.image (fun X => (t,X))
  let finalMenu := (univ.biUnion (fun k => (finals k).image (label k))) ∪ shortMenu
  let layerMenu (j : ℕ) : Finset (Test n) := if (2:ℝ)^j*(1/m) ≤ 1 then
    univ.biUnion (fun k => (layers k j).image (label k)) else ∅
  have counted (f : Budget h t → Finset (Fin h × Finset (Fin n))) (size : ∀ k, (f k).card ≤ C) :
      (univ.biUnion (fun k => (f k).image (label k))).card ≤ Fintype.card (Budget h t)*C := by
    simpa using card_biUnion_le_card_mul univ (fun k => (f k).image (label k)) C
      (fun k _ => card_image_le.trans (size k))
  have Fsize : finalMenu.card ≤ A := by
    have cut := card_union_le (univ.biUnion (fun k => (finals k).image (label k))) shortMenu
    have szL : shortMenu.card ≤ D := card_image_le.trans Lsz
    have hsum := counted finals Fcnt
    dsimp [finalMenu,A]; omega
  have Ssize (j) : (layerMenu j).card ≤ A := by
    dsimp [layerMenu]; split_ifs with hj
    · have z := counted (fun k => layers k j) (fun k => (Scnt k j hj).1); dsimp [A]; omega
    · simp
  have scaleMass (X : Finset (Fin n)) :
      m * ((X.card:ℝ)/n) = (X.card:ℝ)/r := by
    dsimp [m]; field_simp
  have muldiv : m*(1/m)=1 := by field_simp
  have Fmass (z) (hz : z ∈ finalMenu) :
      z.1 ≤ t ∧ m*bias m h t z.1 - 1 ≤ (z.2.card:ℝ)/r := by
    rcases mem_union.mp hz with main | other
    · obtain ⟨k,_,him⟩ := mem_biUnion.mp main
      obtain ⟨y,hy,rfl⟩ := mem_image.mp him
      have hx := mul_le_mul_of_nonneg_left (Flow k y hy) mp.le
      rw [mul_sub, muldiv, scaleMass] at hx
      exact ⟨Nat.le_of_lt_succ (k.val y.1).isLt, hx⟩
    · obtain ⟨X,hX,rfl⟩ := mem_image.mp other
      have B := (weights m mn t le_rfl).2.trans (Lbig X hX)
      have hb := mul_le_mul_of_nonneg_left B mp.le
      rw [scaleMass] at hb
      refine ⟨le_rfl,?_⟩
      change m*bias m h t t - 1 ≤ (X.card:ℝ)/r
      linarith
  have Smass (j z) (hz : z ∈ layerMenu j) :
      z.1 ≤ t ∧ m*bias m h t z.1 + c*2^j ≤ (z.2.card:ℝ)/r := by
    by_cases hj : (2:ℝ)^j*(1/m) ≤ 1
    · simp only [layerMenu,ite_eq_left hj] at hz
      obtain ⟨k,_,him⟩ := mem_biUnion.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp him
      have hq := mul_le_mul_of_nonneg_left ((Scnt k j hj).2 y hy) mp.le
      rw [mul_add,scaleMass,show m*(c*2^j*(1/m))=c*2^j by field_simp] at hq
      exact ⟨Nat.le_of_lt_succ (k.val y.1).isLt,hq⟩
    · simp only [layerMenu,ite_eq_right hj,notMem_empty] at hz
  obtain ⟨last,powLast,hJ⟩ := exists_nat_pow_near hm.le (by norm_num : (1:ℝ)<2)
  let J := last+1
  have bounded (j : ℕ) (hj : (2:ℝ)^j*(1/m) ≤ 1) : j < J := by
    rw [← mul_div_assoc, mul_one, div_le_one mp] at hj
    by_contra! no
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) no).trans hj)) hJ
  have onTest (w : Fin n → Fin r) (S : Finset (Test n)) (y : Test n) (hy : y ∈ S)
      (a : Fin r) (defi : hits y.2 a w ≤ y.1) : w ∈ menuBad r S :=
    mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,defi⟩⟩⟩
  have cover (w) (hw : w ∈ windowBad E r t n P) : w ∈ menuBad r finalMenu ∨
      ∃ j < J, w ∈ menuBad r (layerMenu j) := by
    rcases failureDichotomy E ne hh helly P w ((windowBad_spec E r t n P w).mp hw) with
      ⟨a,U,many,Usz,Ubig,lo⟩ | ⟨Q,col,k,_,ks,Qcov,kdef⟩
    · obtain ⟨X,hX,sub⟩ := Ldet U many Usz Ubig
      left
      apply onTest w finalMenu (t,X) (mem_union_right _ (mem_image_of_mem _ hX)) a
      exact (card_le_card (filter_subset_filter _ sub)).trans lo
    · have ki (i) : k i ≤ t := by
        rw [←ks]; exact single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)
      let code : Budget h t := ⟨fun i => ⟨k i,Nat.lt_succ_of_le (ki i)⟩, ks⟩
      have hit (y : Fin h × Finset (Fin n)) (sub : ∀ j ∈ y.2,(Q y.1).2 < (Q y.1).1 (P j).val) :
          hits y.2 (col y.1) w ≤ idx code y.1 :=
        (card_le_card (filter_subset_filter _ (fun j hj => (mem_capTrace _ _ _).mpr (sub j hj)))).trans
          (kdef y.1)
      rcases detect code (fun i x => (Q i).2 < (Q i).1 x)
        (fun i => ⟨(Q i).1,(Q i).2,fun _ _ => Iff.rfl⟩) Qcov with ⟨y,hy,hsub⟩ | ⟨j,hj,y,hy,hsub⟩
      · left; apply onTest w finalMenu (label code y) (mem_union_left _ (mem_biUnion.mpr
          ⟨code,mem_univ _,mem_image_of_mem _ hy⟩)) (col y.1) (hit y hsub)
      · right; refine ⟨j,bounded j hj,?_⟩; apply onTest w (layerMenu j) (label code y) _ (col y.1) (hit y hsub)
        simp only [layerMenu, ite_eq_left hj]; exact mem_biUnion.mpr ⟨code,mem_univ _,mem_image_of_mem _ hy⟩
  exact ⟨J,finalMenu,layerMenu,by simpa [J] using powLast,Fsize,fun j _ => Ssize j,
    Fmass,fun j _ => Smass j,cover⟩

/-- The complete upper probability inequality follows from the actual
deterministic tests plus the short-cover library. Uniform constants for
all ambient spaces and configurations. -/
theorem upperFromGeometry (tests : WindowTheorem3Target) (shortLib : ShortLibraries)
    (h t : ℕ) (hh : 0 < h) :
    ∃ m₀ K : ℝ, 0 < m₀ ∧ 0 < K ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n:ℝ)/r →
        1-windowWorst E r t n ≤ K * windowRate h t r n := by
  obtain ⟨m₀,A,c,hm₀,hA,hc,menus⟩ := menusFromGeometry tests shortLib h t hh
  let K := (A:ℝ)*Real.exp 1*(Real.exp 1+(1-Real.exp (-c))⁻¹)
  have eclt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hK : 0 < K := by
    dsimp [K]; have ha : 0 < (A:ℝ) := Nat.cast_pos.mpr hA
    have hd : 0 < (1 - Real.exp (-c))⁻¹ := inv_pos.mpr (sub_pos.mpr eclt)
    positivity
  refine ⟨m₀,K,by linarith,hK,?_⟩
  intro V _ _ _ E ne helly r n hr mn
  have hrp : 0 < r := by omega
  obtain ⟨P,top⟩ := (windowWorst_spec E ne r t n hrp).1
  obtain ⟨J,F,S,_,Fs,Ss,Fl,Sl,cov⟩ := menus V E ne helly r n hr mn P
  rw [top]
  exact upperFromMenus _ F S hrp ((n:ℝ)/r) h t c (hm₀.le.trans mn) le_rfl hc Fs Ss
    (fun z hz => (Fl z hz).2) (fun j hj z hz => (Sl j hj z hz).2) cov

end Vale.WindowUpper

