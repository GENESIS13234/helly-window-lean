import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Exact finite fair-sign moment calculation and Paley-Zygmund estimate
used in the companion proof of the random-pair upper count.
No assertion about random spatial geometry is made here.
-/
namespace Vale.CompanionSmall
open Finset
noncomputable section

noncomputable def fairAvg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ w, f w)/(2:ℝ)^n

private theorem fairAvg_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    fairAvg (fun w => f w + g w) = fairAvg f + fairAvg g := by
  simp only [fairAvg, sum_add_distrib, add_div]

private theorem fairAvg_const {n : ℕ} (c : ℝ) :
    fairAvg (fun _ : Fin n → Bool => c) = c := by
  simp [fairAvg, Fintype.card_fun, nsmul_eq_mul]

private theorem fairAvg_mul {n : ℕ} (a : ℝ) (f : (Fin n → Bool) → ℝ) :
    fairAvg (fun w => a*f w) = a*fairAvg f := by
  simp only [fairAvg, ← mul_sum, mul_div_assoc]

private theorem fairAvg_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (h : ∀ w, f w ≤ g w) : fairAvg f ≤ fairAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (by positivity)

private theorem fairAvg_cons {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    fairAvg f =
      (fairAvg (fun w : Fin n → Bool => f (Fin.cons false w)) +
        fairAvg (fun w : Fin n → Bool => f (Fin.cons true w)))/2 := by
  classical
  unfold fairAvg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, ← add_div, pow_succ, div_div]
  rw [add_comm]
  rfl

noncomputable def signedSum {n : ℕ} (a : Fin n → ℝ) (w : Fin n → Bool) : ℝ :=
  ∑ j, a j * (if w j then 1 else -1)

private theorem signedSum_cons {n : ℕ} (a : Fin (n+1) → ℝ)
    (b : Bool) (w : Fin n → Bool) :
    signedSum a (Fin.cons b w) =
      a 0 * (if b then 1 else -1) + signedSum (fun j => a j.succ) w := by
  simp [signedSum, Fin.sum_univ_succ]

/-- The exact second moment of an independent fair-sign linear form. -/
theorem fair_sign_second_moment {n : ℕ} (a : Fin n → ℝ) :
    fairAvg (fun w => (signedSum a w)^2) = ∑ i, (a i)^2 := by
  induction n with
  | zero =>
    simp [signedSum, fairAvg]
  | succ n ih =>
    rw [fairAvg_cons, ← fairAvg_add]
    have he : (fun w : Fin n → Bool =>
        (signedSum a (Fin.cons false w))^2 + (signedSum a (Fin.cons true w))^2) =
        (fun w : Fin n → Bool => 2*(a 0)^2 + 2*(signedSum (fun j => a j.succ) w)^2) := by
      funext w
      simp [signedSum_cons]
      ring
    rw [he, fairAvg_add, fairAvg_const, fairAvg_mul, ih, Fin.sum_univ_succ]
    ring

/-- The exact fourth moment formula, including the diagonal correction. -/
theorem fair_sign_fourth_moment {n : ℕ} (a : Fin n → ℝ) :
    fairAvg (fun w => (signedSum a w)^4) =
      3*(∑ i, (a i)^2)^2 - 2*(∑ i, (a i)^4) := by
  induction n with
  | zero =>
    simp [signedSum, fairAvg]
  | succ n ih =>
    rw [fairAvg_cons, ← fairAvg_add]
    have he : (fun w : Fin n → Bool =>
        (signedSum a (Fin.cons false w))^4 + (signedSum a (Fin.cons true w))^4) =
        (fun w : Fin n → Bool => (2*(a 0)^4 +
          (12*(a 0)^2)*(signedSum (fun j => a j.succ) w)^2) +
          2*(signedSum (fun j => a j.succ) w)^4) := by
      funext w
      simp [signedSum_cons]
      ring
    rw [he, fairAvg_add, fairAvg_add, fairAvg_const, fairAvg_mul, fairAvg_mul,
      fair_sign_second_moment, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    ring

theorem fair_sign_fourth_le {n : ℕ} (a : Fin n → ℝ) :
    fairAvg (fun w => (signedSum a w)^4) ≤ 3*(∑ i, (a i)^2)^2 := by
  rw [fair_sign_fourth_moment]
  have hnon : 0 ≤ ∑ i, (a i)^4 := sum_nonneg (fun i _ => by positivity)
  linarith

/-- Finite second moment estimate. Given nonnegative Z of mean μ>0
and second moment ≤3μ², at least 1/12 of the finite sample space
has Z≥μ/2.  No independence assumption is required in this reduction. -/
theorem finite_second_moment {I : Type*} [Fintype I] [Nonempty I]
    (Z : I → ℝ) (μ : ℝ) (hμ : 0 < μ) (hnon : ∀ i, 0 ≤ Z i)
    (hmean : (∑ i, Z i) = (Fintype.card I:ℝ)*μ)
    (hsecond : (∑ i, (Z i)^2) ≤ 3*(Fintype.card I:ℝ)*μ^2) :
    (Fintype.card I:ℝ)/12 ≤
      ((univ.filter (fun i => μ/2 ≤ Z i)).card : ℝ) := by
  classical
  let N : ℝ := Fintype.card I
  let S := univ.filter (fun i => μ/2 ≤ Z i)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hcomp : ∑ i ∈ Sᶜ, Z i ≤ N*(μ/2) := by
    calc
      _ ≤ ∑ i ∈ Sᶜ, μ/2 := sum_le_sum (fun i hi => by
        have hi' := (mem_compl.mp hi)
        exact le_of_lt (not_le.mp (fun h => hi' (mem_filter.mpr ⟨mem_univ _,h⟩))))
      _ = ((Sᶜ.card):ℝ)*(μ/2) := by simp [nsmul_eq_mul]
      _ ≤ N*(μ/2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [N]
        exact_mod_cast (Sᶜ.card_le_univ)
  have hsum : ∑ i ∈ S, Z i + ∑ i ∈ Sᶜ, Z i = N*μ := by
    rw [sum_add_sum_compl, hmean]
  have hlow : N*μ/2 ≤ ∑ i ∈ S, Z i := by linarith
  have hcs : (∑ i ∈ S, Z i)^2 ≤ (S.card:ℝ)*(∑ i ∈ S, (Z i)^2) := by
    simpa [nsmul_eq_mul] using
      (sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) Z)
  have hsub : ∑ i ∈ S, (Z i)^2 ≤ ∑ i, (Z i)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hupper : (∑ i ∈ S, Z i)^2 ≤ (S.card:ℝ)*(3*N*μ^2) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hsecond) (by positivity))
  have hsq : (N*μ/2)^2 ≤ (∑ i ∈ S, Z i)^2 :=
    pow_le_pow_left₀ (by positivity) hlow _
  have hr : (N/12)*(3*N*μ^2) ≤ (S.card:ℝ)*(3*N*μ^2) := by
    calc
      _ = (N*μ/2)^2 := by ring
      _ ≤ _ := hsq.trans hupper
  exact le_of_mul_le_mul_right hr (by positivity)

/-- In the manuscript's random-pair argument, each weighted fair-sign
cell sum reaches half its variance in square with probability ≥1/12
if the variance is positive. -/
theorem weighted_sign_cell_probability {n : ℕ} (a : Fin n → ℝ)
    (hvar : 0 < ∑ i, (a i)^2) :
    (1:ℝ)/12 ≤
      ((univ.filter (fun w : Fin n → Bool =>
        (∑ i, (a i)^2)/2 ≤ (signedSum a w)^2)).card : ℝ)/(2:ℝ)^n := by
  classical
  have h2 := fair_sign_second_moment a
  have h4 := fair_sign_fourth_le a
  have hden : 0 < (2:ℝ)^n := by positivity
  unfold fairAvg at h2 h4
  have hcard : (Fintype.card (Fin n → Bool):ℝ) = (2:ℝ)^n := by simp
  have hemean : (∑ w : Fin n → Bool, (signedSum a w)^2) =
      (Fintype.card (Fin n → Bool):ℝ)*(∑ i, (a i)^2) := by
    rw [hcard, mul_comm]
    exact (div_eq_iff hden.ne').mp h2
  have hsecond : (∑ w : Fin n → Bool, ((signedSum a w)^2)^2) ≤
      3*(Fintype.card (Fin n → Bool):ℝ)*(∑ i, (a i)^2)^2 := by
    rw [hcard]
    have h := (div_le_iff₀ hden).mp h4
    simp_rw [← pow_mul] at *
    nlinarith only [h]
  have hz := finite_second_moment (fun w : Fin n → Bool => (signedSum a w)^2) _ hvar (fun _ => sq_nonneg _) hemean hsecond
  rw [hcard] at hz
  apply (le_div_iff₀ hden).mpr
  linarith

end
end Vale.CompanionSmall
