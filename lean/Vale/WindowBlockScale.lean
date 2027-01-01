import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §8 block size and cost, uniform before the choice of geometry or
colours. The terminal union bound absorbs any fixed power of m in the
NUMBER of tests, not just their logarithmic count. -/
namespace Vale.WindowBlockScale
open Finset

noncomputable def unitRate (h t : ℕ) (m : ℝ) :=
  m^((t:ℝ)/h) * Real.exp (-m/h)

noncomputable def block (h t : ℕ) (κ m : ℝ) : ℕ := ⌊κ / unitRate h t m⌋₊

/-- Quantitative floor controls and enough block size even if the number
of tests is bounded by C(2+m). This weaker count than O(log m) is useful
when the dyadic index range is coarsely truncated at floor(m)+1. -/
theorem block_choice (h t : ℕ) (hh : 0 < h) (κ C : ℝ) (hk : 0 < κ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℝ, M ≤ m →
      let q := unitRate h t m
      let b := block h t κ m
      2 ≤ b ∧ 400*m*C*(2+m) ≤ (b:ℝ) ∧ (b:ℝ) ≤ κ/q ∧ κ/q ≤ 2*b := by
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr hh
  let c := 2408*(C+1)
  have cp : 0 < c := by dsimp [c]; positivity
  have T := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((t:ℝ)/h + (2:ℕ)) (1/h) (by positivity)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (T.eventually_lt_const (div_pos hk cp))
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro m hm
  have m1 := (le_max_left 1 M).trans hm
  have mp := zero_lt_one.trans_le m1
  have qp : 0 < unitRate h t m := by unfold unitRate; positivity
  have H := hM m ((le_max_right _ _).trans hm)
  change m^((t:ℝ)/h + ((2:ℕ):ℝ))*Real.exp (-(1/(h:ℝ))*m) < κ/c at H
  rw [Real.rpow_add_natCast mp.ne',show -(1/(h:ℝ))*m= -m/h by ring] at H
  have e : c*m^2*unitRate h t m ≤ κ := by
    have := (lt_div_iff₀ cp).mp H
    unfold unitRate; linarith only [this]
  have bnd : c*m^2 ≤ κ/unitRate h t m := (le_div_iff₀ qp).mpr e
  have m2 : 1 ≤ m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr m1) mp.le]
  have two : 2 ≤ κ/unitRate h t m := by
    apply le_trans _ bnd
    dsimp [c]; nlinarith [mul_nonneg hC (sq_nonneg m)]
  let b := block h t κ m
  have b2 : 2 ≤ b := Nat.le_floor (by exact_mod_cast two)
  have blo : (b:ℝ) ≤ κ/unitRate h t m := Nat.floor_le (div_nonneg hk.le qp.le)
  have bx : κ/unitRate h t m < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have bhi : κ/unitRate h t m ≤ 2*b := by
    have : (2:ℝ) ≤ b := by exact_mod_cast b2
    linarith
  refine ⟨b2,?_,blo,bhi⟩
  have cc : C*m ≤ C*m^2 := mul_le_mul_of_nonneg_left
    (show m ≤ m^2 by nlinarith [mul_nonneg mp.le (sub_nonneg.mpr m1)]) hC
  dsimp [c] at bnd
  nlinarith only [bhi,bnd,cc,mul_nonneg hC (sq_nonneg m),sq_nonneg m]

/-- Convert the tree exponent r/b to the rate, without dropping floor
errors, or the r<b branch to a small-rate instance. -/
theorem block_cases {r b : ℕ} {κ q : ℝ} (hb : 0 < b) (hk : 0 < κ) (hq : 0 < q)
    (low : (b:ℝ) ≤ κ/q) (hi : κ/q ≤ 2*b) :
    (r < b → (r:ℝ)*q < κ) ∧ (r:ℝ)/b ≤ (2/κ)*((r:ℝ)*q) := by
  constructor
  · intro small
    exact (lt_div_iff₀ hq).mp ((Nat.cast_lt.mpr small).trans_le low)
  · have h := (div_le_iff₀ hq).mp hi
    rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
    have eq : (2/κ)*((r:ℝ)*q)*b = ((r:ℝ)*(2*b*q))/κ := by ring
    rw [eq,le_div_iff₀ hk]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The worst allowed k-dependent factor introduced by replacing m with
m+1 in a terminal block. -/
private theorem cost_one (h t k : ℕ) (m μ u : ℝ) (hm : 1 ≤ m) (hk : k ≤ t)
    (mean : m/h + ((k:ℝ)-(t:ℝ)/h)*Real.log m + u ≤ μ) :
    (m+1)^k*Real.exp (2-μ) ≤ (2:ℝ)^t * Real.exp 2 * unitRate h t m * Real.exp (-u) := by
  have mp : 0 < m := zero_lt_one.trans_le hm
  have powB : (m+1)^k ≤ (2:ℝ)^t*m^k := by
    calc
      _ ≤ (2*m)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (pow_nonneg mp.le _)
  let a := m/h + ((k:ℝ)-(t:ℝ)/h)*Real.log m
  have dec : Real.exp (2-μ) ≤ Real.exp (2-a-u) := Real.exp_le_exp.mpr (by change a+u ≤ μ at mean; linarith)
  refine (mul_le_mul powB dec (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast m k, Real.rpow_def_of_pos mp, unitRate, Real.rpow_def_of_pos mp]
  rw [show (2:ℝ)^t*Real.exp (Real.log m*k)*Real.exp (2-a-u) =
     (2:ℝ)^t*(Real.exp (Real.log m*k)*Real.exp (2-a-u)) by ring,← Real.exp_add]
  have eq1 : Real.log m*k+(2-a-u) = 2+Real.log m*((t:ℝ)/h)+(-m/h)+(-u) := by dsimp [a]; ring
  rw [eq1,Real.exp_add,Real.exp_add,Real.exp_add]; ring

/-- The full-set bookkeeping test has budget zero and mean m, even when
h=1 so that it has no extra exponential surplus. -/
theorem full_cost (h t : ℕ) (hh : 0 < h) (m : ℝ) (hm : 1 ≤ m) :
    Real.exp (2-m) ≤ Real.exp 2 * unitRate h t m := by
  have hp1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ms : m/(h:ℝ) ≤ m := div_le_self (by linarith) hp1
  have pow1 : 1 ≤ m^((t:ℝ)/h) := Real.one_le_rpow hm (by positivity)
  unfold unitRate
  rw [sub_eq_add_neg,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Real.exp_le_exp.mpr (show -m ≤ -m/(h:ℝ) by rw [neg_div]; exact neg_le_neg ms)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le pow1)

private theorem summableDyadic (c : ℝ) (hc : 0<c) (J : ℕ) :
    ∑ j ∈ range J, Real.exp (-c*(2:ℝ)^j) ≤ (1-Real.exp (-c))⁻¹ := by
  have lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have non := (Real.exp_pos (-c)).le
  calc
    _ ≤ ∑ j ∈ range J, (Real.exp (-c))^j := by
      apply sum_le_sum
      intro j _
      rw [← Real.exp_nat_mul, mul_comm (j:ℝ)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (show (j:ℝ)≤2^j by exact_mod_cast (show j<2^j from Nat.lt_two_pow_self).le) (by linarith)
    _ ≤ ∑' j : ℕ, (Real.exp (-c))^j := (summable_geometric_of_lt_one non lt).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := tsum_geometric_of_lt_one non lt

noncomputable def costK (t C : ℕ) (c : ℝ) : ℝ :=
  Real.exp 2 + C * (2:ℝ)^t * Real.exp 2 * (Real.exp 1 + (1 - Real.exp (-c))⁻¹)

theorem costK_pos (t C : ℕ) {c : ℝ} (hc : 0 < c) : 0 < costK t C c := by
  have H : 0 < (1-Real.exp (-c))⁻¹ := inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
  unfold costK; positivity

/-- Cost for the disjoint flattening: one full row, finals, and the
finite dyadic layers. Duplicated tests are counted rather than discarded. -/
theorem terminal_cost_sum {I : Type*} (h t C J : ℕ) (hh : 0<h)
    (m c : ℝ) (hm : 1≤m) (hc : 0<c) (k : I → ℕ) (μ : I → ℝ)
    (F : Finset I) (S : ℕ → Finset I)
    (fc : F.card ≤ C) (sc : ∀ j<J, (S j).card ≤ C)
    (fm : ∀ i∈F, k i≤t ∧ m/h + ((k i:ℝ)-(t:ℝ)/h)*Real.log m - 1 ≤ μ i)
    (sm : ∀ j<J, ∀ i∈S j, k i≤t ∧ m/h + ((k i:ℝ)-(t:ℝ)/h)*Real.log m + c*2^j ≤ μ i) :
    Real.exp (2-m) + (∑ i∈F, (m+1)^(k i)*Real.exp (2-μ i)) +
      (∑ j∈range J, ∑ i∈S j,(m+1)^(k i)*Real.exp (2-μ i)) ≤ costK t C c * unitRate h t m := by
  classical
  let f (i : I) := (m+1)^(k i)*Real.exp (2-μ i)
  let U := (2:ℝ)^t*Real.exp 2*unitRate h t m
  have Upos : 0 ≤ U := by dsimp [U,unitRate]; positivity
  have full := full_cost h t hh m hm
  have base : (∑ i∈F, f i) ≤ C*(U*Real.exp 1) := by
    apply (sum_le_sum (s:=F) (fun i hi => (cost_one h t (k i) m (μ i) (-1) hm (fm i hi).1 (by linarith only [(fm i hi).2])))).trans
    simp only [neg_neg, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fc) (mul_nonneg Upos (Real.exp_pos _).le)
  have each (j : ℕ) (hj : j<J) : (∑ i∈S j, f i) ≤ C*U*Real.exp (-c*2^j) := by
    apply (sum_le_sum (s:=S j) (fun i hi => cost_one h t (k i) m (μ i) (c*2^j) hm
      (sm j hj i hi).1 (sm j hj i hi).2)).trans
    simp only [sum_const,nsmul_eq_mul,neg_mul]
    rw [mul_assoc (C:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sc j hj)) (mul_nonneg Upos (Real.exp_pos _).le)
  have dyad : (∑ j∈range J, ∑ i∈S j, f i) ≤ C*U*(1-Real.exp (-c))⁻¹ := by
    apply (sum_le_sum (fun j hj => each j (mem_range.mp hj))).trans
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (summableDyadic c hc J) (mul_nonneg (Nat.cast_nonneg _) Upos)
  refine (add_le_add (add_le_add full base) dyad).trans_eq ?_
  unfold costK
  dsimp [U]
  ring

/-- Arbitrary test indices, allowing overlap between different tiers and
any duplicates of the underlying geometric label set. Short-cover tests
can be in F: the same lower mean follows from their fixed positive surplus
after the sufficiently-large-m bias cutoff. i₀ is the extra bookkeeping row. -/
theorem terminal_cost {I : Type*} [Fintype I] (h t C J : ℕ) (hh : 0<h)
    (m c : ℝ) (hm : 1≤m) (hc : 0<c) (i₀ : I) (k : I → ℕ) (μ : I → ℝ)
    (F : Finset I) (S : ℕ → Finset I)
    (cover : ∀ i, i=i₀ ∨ i∈F ∨ ∃ j<J, i∈S j)
    (fullK : k i₀=0) (fullM : μ i₀=m)
    (fc : F.card ≤ C) (sc : ∀ j<J, (S j).card ≤ C)
    (fm : ∀ i∈F, k i≤t ∧ m/h + ((k i:ℝ)-(t:ℝ)/h)*Real.log m - 1 ≤ μ i)
    (sm : ∀ j<J, ∀ i∈S j, k i≤t ∧ m/h + ((k i:ℝ)-(t:ℝ)/h)*Real.log m + c*2^j ≤ μ i) :
    ∑ i, (m+1)^(k i)*Real.exp (2-μ i) ≤ costK t C c * unitRate h t m := by
  classical
  let f (i : I) := (m+1)^(k i)*Real.exp (2-μ i)
  let U := (2:ℝ)^t*Real.exp 2*unitRate h t m
  have Upos : 0 ≤ U := by dsimp [U,unitRate]; positivity
  have pos (i) : 0 ≤ f i := by dsimp [f]; positivity
  let sel (X : Finset I) (i : I) := if i ∈ X then f i else 0
  have selpos (X) (i) : 0 ≤ sel X i := by dsimp [sel]; split <;> first | exact pos _ | rfl
  have pc (i) : f i ≤ (if i=i₀ then f i else 0) + sel F i + ∑ j ∈ range J, sel (S j) i := by
    have a : 0 ≤ (if i=i₀ then f i else 0) := by split <;> first | exact pos _ | rfl
    have b := selpos F i
    have d := sum_nonneg (s:=range J) (fun j _ => selpos (S j) i)
    rcases cover i with H|H|⟨j,hj,H⟩
    · rw [if_pos H]; linarith only [b,d]
    · have eq : sel F i = f i := if_pos H
      linarith only [eq,a,d]
    · have single := single_le_sum (f:=fun j => sel (S j) i) (fun j _ => selpos _ _) (mem_range.mpr hj)
      rw [show sel (S j) i = f i from if_pos H] at single
      linarith only [single,a,b]
  have selSum (X : Finset I) : (∑ i, sel X i) = ∑ i ∈ X, f i := by simp [sel,sum_ite_mem]
  have coverSum := sum_le_sum (s:=univ) (fun i _ => pc i)
  rw [sum_add_distrib,sum_add_distrib] at coverSum
  simp only [Fintype.sum_ite_eq', selSum] at coverSum
  rw [sum_comm (s:= (univ:Finset I)) (t:=range J)] at coverSum
  simp only [selSum] at coverSum
  have full : f i₀ ≤ Real.exp 2*unitRate h t m := by
    simpa [f,fullK,fullM] using full_cost h t hh m hm
  apply coverSum.trans
  rw [show f i₀ = Real.exp (2-m) by simp [f,fullK,fullM]]
  exact terminal_cost_sum h t C J hh m c hm hc k μ F S fc sc fm sm

/-- A single κ small enough for both the additive tail C₀R and the
conditional terminal union bound simultaneously. -/
theorem choose_kappa (K C₀ : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C₀) :
    ∃ κ : ℝ, 0 < κ ∧ 2*κ*K ≤ 1/2 ∧ C₀*κ ≤ 1/2 := by
  let d := 4*(1+K+C₀)
  have dp : 0 < d := by dsimp [d]; positivity
  refine ⟨1/d,one_div_pos.mpr dp,?_,?_⟩
  · rw [show 2*(1/d)*K=2*K/d by ring,div_le_iff₀ dp]; dsimp [d]; linarith
  · rw [show C₀*(1/d)=C₀/d by ring,div_le_iff₀ dp]; dsimp [d]; linarith

theorem terminal_small {sum q K κ : ℝ} {b : ℕ} (hq : 0 < q) (hK : 0 ≤ K)
    (hκ : 2*κ*K ≤ 1/2) (hb : (b:ℝ) ≤ κ/q) (bound : sum ≤ K*q) :
    (2*(b:ℝ))*sum ≤ 1/2 := by
  have bq := (le_div_iff₀ hq).mp hb
  calc
    _ ≤ (2*(b:ℝ))*(K*q) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = 2*((b:ℝ)*q)*K := by ring
    _ ≤ 2*κ*K := mul_le_mul_of_nonneg_right (by linarith only [bq]) hK
    _ ≤ _ := hκ

end Vale.WindowBlockScale
