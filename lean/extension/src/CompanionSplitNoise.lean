import CompanionBiasedLaw
import CompanionRareAssembly

namespace Vale.CompanionBiased
open Finset Vale.WindowLog Vale.WindowUpper Vale.CompanionLarge Vale.CompanionPacking
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

theorem growth_pull {n N v : ℕ} {F : Finset (Finset (Fin n))} {C : ℝ}
    (growth : PolynomialGrowth F C v) (f : Fin N → Fin n) :
    PolynomialGrowth (F.image (pull f)) C v := by
  intro L s
  rw [image_image,show pull s ∘ pull f = pull (f ∘ s) by
    funext H
    ext j
    simp [pull,Function.comp_def]]
  exact growth L (f ∘ s)

/-- The common restriction must be measured at its own population size.
Reindex the retained label subset exactly, independently of its geometry. -/
theorem pull_sum_eq {n : ℕ} (S H : Finset (Fin n))
    (e : Fin S.card ≃ ↥S) (g : Fin n → ℝ) :
    (∑ a ∈ pull (fun j => (e j).val) H, g (e a).val) =
      ∑ j ∈ H∩S, g j := by
  classical
  let f : Fin S.card → Fin n := fun j => (e j).val
  have fi : Function.Injective f := fun a b eq => e.injective (Subtype.ext eq)
  have im : (pull f H).image f = H∩S := by
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_inter.mpr ⟨(mem_filter.mp ha).2,(e a).property⟩
    · intro hj
      let a := e.symm ⟨j,(mem_inter.mp hj).2⟩
      have eq : f a = j := by simp [f,a]
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ (mem_inter.mp hj).1⟩,eq⟩
  rw [← im, sum_image fi.injOn]

/-- Weighted Boolean law transfers the restricted-family good event
back to all original labels without reducing the event predicate. -/
theorem iid_pull_event_eq {n : ℕ} (F : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (e : Fin S.card ≃ ↥S) (p T : ℝ) :
    (∑ s : Fin S.card → Bool, iid p s*(if ∀ H ∈ F,
      |∑ j ∈ pull (fun a => (e a).val) H,zcoin p (s j)|≤T then (1:ℝ) else 0)) =
      ∑ s : Fin n → Bool, if ∀ H ∈ F,
        |∑ a ∈ H∩S,zcoin p (s a)|≤T then iid p s else 0 := by
  classical
  let Good (s : Fin S.card → Bool) := ∀ H ∈ F,
    |∑ j ∈ pull (fun a => (e a).val) H,zcoin p (s j)|≤T
  let G : (Fin S.card → Bool) → ℝ := fun s => if Good s then 1 else 0
  have eq₁ := iid_reindex e p G
  have eq₂ := iid_marginal S p (fun x => G (x ∘ e))
  have eq₃ : (∑ s : Fin n→Bool, iid p s*G ((fun j : ↥S => s j.val) ∘ e)) =
      ∑ s : Fin n→Bool, if ∀ H∈F, |∑ a∈H∩S,zcoin p (s a)|≤T then iid p s else 0 := by
    apply sum_congr rfl
    intro s _
    have eq : Good ((fun j : ↥S => s j.val) ∘ e) ↔
        ∀ H ∈ F, |∑ a ∈ H∩S,zcoin p (s a)| ≤ T := by
      unfold Good
      simp only [Function.comp_def]
      constructor <;> intro H X hX
      · have eqsum := pull_sum_eq S X e (fun a => zcoin p (s a))
        exact eqsum ▸ H X hX
      · have eqsum := pull_sum_eq S X e (fun a => zcoin p (s a))
        exact eqsum.symm ▸ H X hX
    unfold G
    by_cases h : Good ((fun j : ↥S => s j.val) ∘ e)
    · rw [if_pos h,if_pos (eq.mp h),mul_one]
    · rw [if_neg h,if_neg (fun H => h (eq.mpr H)),mul_zero]
  calc
    _ = ∑ s : Fin S.card→Bool, iid p s*G s := by
      apply sum_congr rfl
      intro s _
      unfold G Good
      split_ifs <;> simp_all
    _ = _ := eq₁.symm.trans (eq₂.symm.trans eq₃)

set_option maxHeartbeats 1000000 in
/-- A rational split's simultaneous count-error bound from polynomial
trace growth, with no dependence on the number of traces or ambient
label count beyond the actual retained population. -/
theorem uniform_split_from_growth (C : ℝ) (v : ℕ) (hv : 0 < v) (hC : 0 ≤ C) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {n : ℕ} (F : Finset (Finset (Fin n))),
      PolynomialGrowth F C v → ∀ m : ℝ, 0 < m → ∀ b : ℕ, 0 < b →
      UniformSplitNoise F m (A₀*Real.sqrt m) b := by
  classical
  let u : ℝ := Real.log 8
  let K := max 1 ((C*(4*(v:ℝ)+3)^v)^2)
  let q₀ := 2*(v:ℝ)*Real.log 16
  let B := u+2*Real.log K+2*q₀+1
  let M := 2*Real.sqrt (4*B)+Real.sqrt (2*(u+Real.log K))
  let A₀ := M+1
  have un : 0 ≤ u := Real.log_nonneg (by norm_num)
  have Kn : 1 ≤ K := le_max_left _ _
  have qn : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have ln : 0 ≤ Real.log K := Real.log_nonneg Kn
  have Bp : 0 < B := by dsimp [B]; linarith
  have Mn : 0 ≤ M := by dsimp [M]; positivity
  have Apos : 0 < A₀ := by dsimp [A₀]; linarith
  refine ⟨A₀,Apos,?_⟩
  intro n F growth m hm b hb l hl S lo hi q hq
  let p := (q:ℝ)/(l:ℝ)
  let N := S.card
  have hlp : 0 < l := hb.trans_le hl
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr hlp
  have Npos : 0 < N := by
    have H := (div_pos (mul_pos hm lp) (by norm_num : (0:ℝ)<2)).trans_le lo
    exact_mod_cast H
  let e : Fin N ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let f : Fin N → Fin n := fun j => (e j).val
  let F' := F.image (pull f)
  have growth' : PolynomialGrowth F' C v := growth_pull growth f
  obtain ⟨D,_,hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin l))) (n := q) (by simpa using hq)
  obtain ⟨bad,hbad,hgood⟩ := polynomial_trace_full_supremum Npos hlp F' C u v hv hC un growth' D
  have err (w : Fin N → Fin l) (hw : w ∉ bad) (H : Finset (Fin n)) (hH : H∈F) :
      |centeredSetCount (pull f H) D w| ≤ 2*(A₀*Real.sqrt m)*Real.sqrt (l:ℝ) := by
    have H := hgood w hw (pull f H) (mem_image.mpr ⟨H,hH,rfl⟩)
    change _ ≤ 2*Real.sqrt (4*(N:ℝ)*B)+Real.sqrt (2*(N:ℝ)*(u+Real.log K)) at H
    have heq : 2*Real.sqrt (4*(N:ℝ)*B)+Real.sqrt (2*(N:ℝ)*(u+Real.log K)) =
        M*Real.sqrt (N:ℝ) := by
      rw [show 4*(N:ℝ)*B = (N:ℝ)*(4*B) by ring,
        show 2*(N:ℝ)*(u+Real.log K) = (N:ℝ)*(2*(u+Real.log K)) by ring,
        Real.sqrt_mul (Nat.cast_nonneg N),Real.sqrt_mul (Nat.cast_nonneg N)]
      dsimp [M]
      ring
    have hN : (N:ℝ) ≤ 2*m*(l:ℝ) := hi
    have hs := Real.sqrt_le_sqrt hN
    rw [Real.sqrt_mul (by positivity : (0:ℝ)≤2*m),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hs
    have s2 : Real.sqrt 2 ≤ (2:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
    have hs' : Real.sqrt (N:ℝ) ≤ 2*Real.sqrt m*Real.sqrt (l:ℝ) :=
      hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 (Real.sqrt_nonneg m))
        (Real.sqrt_nonneg (l:ℝ)))
    calc
      _ ≤ M*Real.sqrt (N:ℝ) := H.trans_eq heq
      _ ≤ M*(2*Real.sqrt m*Real.sqrt (l:ℝ)) := mul_le_mul_of_nonneg_left hs' Mn
      _ ≤ _ := by
        dsimp [A₀]
        nlinarith only [mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg (l:ℝ))]
  let Good (s : Fin N → Bool) := ∀ H ∈ F,
    |∑ a ∈ pull f H, zcoin p (s a)| ≤ 2*(A₀*Real.sqrt m)*Real.sqrt (l:ℝ)
  have good (w : Fin N → Fin l) (hw : w∉bad) : Good (fun a => decide (w a∈D)) := by
    intro H hH
    have E := subset_count_as_noise D (pull f H) w
    rw [hD] at E
    change |∑ a ∈ pull f H,zcoin p (decide (w a∈D))| ≤ _
    rw [← E]
    exact err w hw H hH
  have ubad : mass bad ≤ 1/2 := by
    have H := hbad
    change mass bad ≤ 4*Real.exp (-u) at H
    dsimp [u] at H
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<8)] at H
    norm_num at H
    exact H
  have hcomp : mass badᶜ = 1-mass bad := by
    unfold mass
    have eq : (badᶜ.card:ℝ)+bad.card=(l:ℝ)^N := by
      exact_mod_cast (by simpa using bad.card_compl_add_card : badᶜ.card+bad.card=l^N)
    have den : 0 < (l:ℝ)^N := pow_pos lp _
    field_simp
    linarith
  have lower : (1/2:ℝ) ≤ avg (fun w : Fin N → Fin l =>
      if Good (fun a => decide (w a∈D)) then (1:ℝ) else 0) := by
    have H : badᶜ ⊆ univ.filter (fun w : Fin N → Fin l =>
      Good (fun a => decide (w a∈D))) := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _,good w (mem_compl.mp hw)⟩
    have massbd := massMono H
    rw [hcomp] at massbd
    have eqm : mass (univ.filter (fun w : Fin N→Fin l => Good (fun a => decide (w a∈D)))) =
        avg (fun w : Fin N→Fin l => if Good (fun a => decide (w a∈D)) then (1:ℝ) else 0) := by
      symm
      simpa only [mem_filter,mem_univ,true_and] using (Vale.CompanionUpper.avg_indicator_mass
        (univ.filter (fun w : Fin N→Fin l => Good (fun a => decide (w a∈D)))))
    rw [eqm] at massbd
    linarith only [ubad,massbd]
  rw [subset_colour_pushforward hlp D (fun s => if Good s then (1:ℝ) else 0),hD] at lower
  have H := iid_pull_event_eq F S e p (2*(A₀*Real.sqrt m)*Real.sqrt (l:ℝ))
  exact lower.trans_eq H

end
end Vale.CompanionBiased
