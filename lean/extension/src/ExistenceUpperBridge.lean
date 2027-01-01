import UpperRounding
import QuantileBase
import ShortWitness
import CompanionTargets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- The exact halfspace multicolour discrepancy estimate needed by the
existence correction.  This is a mathematical premise, NOT a proved theorem. -/
def UniformMulticolourDiscrepancy (d : ℕ) (K : ℝ) : Prop :=
  ∀ m r : ℕ, 0 < m → 2 ≤ r →
    ∀ P : Fin (r*m) → ↥(Set.univ : Set (Vale.Companion.Point d)),
      ∃ w : Fin (r*m) → Fin r,
        ∀ (g : Module.Dual ℝ (Vale.Companion.Point d)) (b : ℝ) (c : Fin r),
          |((univ.filter (fun j => w j=c ∧ b≤g (P j).val)).card : ℝ)
            - ((univ.filter (fun j => b≤g (P j).val)).card : ℝ)/r|
          ≤ K * Real.rpow (m : ℝ) (Vale.Companion.alpha d)

/-- Actual geometric success follows from every trace's discrepancy,
not from a surrogate probability or altered deletion rule. -/
theorem discrepancy_implies_success {d n r t : ℕ} (hr:0<r)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d))) (w : Fin n → Fin r)
    (D : ℝ) (hD:0≤D)
    (disc : ∀ (g : Module.Dual ℝ (Vale.Companion.Point d)) (b : ℝ) (c : Fin r),
      |((univ.filter (fun j => w j=c ∧ b≤g (P j).val)).card : ℝ)
        - ((univ.filter (fun j => b≤g (P j).val)).card : ℝ)/r| ≤ D)
    (gap : (t:ℝ)+((d:ℝ)+1)*D < (n:ℝ)/r) :
    ¬ WindowFail Set.univ t P w := by
  classical
  intro hbad
  obtain ⟨S,g,b,hS,hcover,hbudget⟩ := euclidean_short_witness_closed P w hbad
  let T (a : Fin r) : Finset (Fin n) := univ.filter (fun j => b a≤g a (P j).val)
  let X (a : Fin r) : Finset (Fin n) := univ.filter (fun j => w j=a ∧ b a≤g a (P j).val)
  have hu : (univ : Finset (Fin n)) ⊆ S.biUnion T := by
    intro j _
    obtain ⟨a,ha,h⟩ := hcover j
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hN : n ≤ ∑ a ∈ S, (T a).card := by
    simpa using (card_le_card hu).trans card_biUnion_le
  have hL : (n:ℝ) ≤ ∑ a ∈ S, ((T a).card:ℝ) := by exact_mod_cast hN
  have hR : (0:ℝ)<r := by exact_mod_cast hr
  have hq : ∀ a ∈ S, ((T a).card:ℝ)/r ≤ ((X a).card:ℝ)+D := by
    intro a _
    have h := (abs_le.mp (disc (g a) (b a) a)).1
    change -D ≤ ((X a).card:ℝ)-((T a).card:ℝ)/r at h
    linarith
  have hsum := sum_le_sum hq
  rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hB : (∑ a ∈ S, ((X a).card:ℝ)) ≤ t := by exact_mod_cast hbudget
  have hsdim : S.card≤d+1 := by simpa only [Vale.Companion.Point, Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hS
  have hsdimR : (S.card:ℝ)≤(d:ℝ)+1 := by exact_mod_cast hsdim
  have hsd := mul_le_mul_of_nonneg_right hsdimR hD
  have hh := div_le_div_of_nonneg_right hL hR.le
  linarith

/-- Upper side of Corollary 4, conditional ONLY on the stated
multicolour discrepancy bound.  The discrepancy theorem remains separate. -/
theorem existence_correction_upper_of_discrepancy (d : ℕ) (hd:2≤d)
    (K : ℝ) (hK:0<K) (disc : UniformMulticolourDiscrepancy d K) :
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, ∀ t≥t₀, ∀ r : ℕ, 2≤r →
      ∃ n : ℕ, Vale.Companion.ExistsQuantile d r t n ∧
        (n:ℝ)-(r:ℝ)*t ≤ C*(r:ℝ)*Real.rpow (t:ℝ) (Vale.Companion.alpha d) := by
  let A := Vale.Companion.alpha d
  let D : ℝ := ((d:ℝ)+1)*K
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hA0 : 0≤A := by
    dsimp [A,Vale.Companion.alpha]
    exact div_nonneg (by linarith) (by positivity)
  have hA1 : A≤1/2 := by
    dsimp [A,Vale.Companion.alpha]
    apply (div_le_iff₀ (by positivity : 0<2*(d:ℝ))).2
    ring_nf
    linarith
  obtain ⟨C,hC,t₀,Hround⟩ := round_excess A D hA0 hA1 (by dsimp [D]; positivity)
  refine ⟨C,hC,t₀,?_⟩
  intro t ht r hr
  obtain ⟨m,mpos,hgap,hmR⟩ := Hround t ht
  have H (P : Fin (r*m) → ↥(Set.univ : Set (Vale.Companion.Point d))) :
      ∃ w : Fin (r*m) → Fin r, ¬WindowFail Set.univ t P w := by
    obtain ⟨w,hw⟩ := disc m r mpos hr P
    refine ⟨w, discrepancy_implies_success (by omega) P w
      (K*Real.rpow (m:ℝ) A) (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg m) A)) hw ?_⟩
    have hrR : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
    push_cast
    rw [mul_comm (r:ℝ),mul_div_cancel_right₀ _ hrR]
    simpa only [D,mul_assoc] using hgap
  obtain ⟨n,hn,hnle⟩ := existence_quantile_of_configuration_bound
    (Nat.mul_pos (by omega) mpos) H
  refine ⟨n,hn,?_⟩
  have hnR : (n:ℝ)≤(r:ℝ)*(m:ℝ) := by exact_mod_cast hnle
  have hmul := mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg r)
  nlinarith

end
end Vale.CompanionSmall
