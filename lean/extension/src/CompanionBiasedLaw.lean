import CompanionBiasedConcentration
import Vale.WindowLog

namespace Vale.CompanionBiased
open Finset Vale.WindowLog Vale.CompanionLarge
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- Under uniform independent colours, membership in a fixed subset
is exactly the Bernoulli product law with probability |C|/b. -/
theorem subset_colour_pushforward {n b : ℕ} (hb : 0 < b)
    (C : Finset (Fin b)) (G : (Fin n → Bool) → ℝ) :
    avg (fun w : Fin n → Fin b => G (fun j => decide (w j ∈ C))) =
      ∑ s : Fin n → Bool, iid ((C.card:ℝ)/b) s * G s := by
  classical
  let p := (C.card:ℝ)/(b:ℝ)
  let f : Fin b → Bool := fun a => decide (a∈C)
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have h (c : Bool) : (∑ v : Fin b, if f v = c then (1/(b:ℝ)) else 0) = coin p c := by
    cases c
    · have hc : (∑ v : Fin b, if v ∉ C then (1:ℝ) else 0) = ((Cᶜ).card:ℝ) := by
        simp [← Finset.mem_compl]
      have eq : (∑ v : Fin b, if f v = false then (1/(b:ℝ)) else 0) =
          ((Cᶜ).card:ℝ)/(b:ℝ) := by
        rw [← hc, sum_div]
        apply sum_congr rfl
        intro v _
        by_cases H : v ∈ C <;> simp [f,H]
      rw [eq]
      have nc : ((Cᶜ).card:ℝ)+(C.card:ℝ)=b := by
        exact_mod_cast (by simpa using C.card_compl_add_card : Cᶜ.card+C.card=b)
      simp only [coin,Bool.false_eq_true,if_false,p]
      field_simp
      linarith
    · have hc : (∑ v : Fin b, if v ∈ C then (1:ℝ) else 0) = (C.card:ℝ) := by simp
      rw [show coin p true = p by simp [coin]]
      dsimp [p]
      rw [← hc, sum_div]
      apply sum_congr rfl
      intro v _
      by_cases H : v∈C <;> simp [f,H]
  have H := word_map (D:=Fin n) f (fun _ => 1/(b:ℝ)) (coin p) h G
  simp only [iid,prod_const,card_univ,Fintype.card_fin,one_div,inv_pow] at H
  change avg (fun w : Fin n → Fin b => G (fun j => decide (w j∈C))) =
    ∑ y : Fin n → Bool, (∏ j, coin p (y j))*G y
  rw [← H]
  unfold avg
  rw [div_eq_mul_inv, mul_comm, mul_sum]
  exact sum_congr rfl (fun w _ => by rfl)

/-- The centered subset count is precisely the Bernoulli centered sum
after applying the subset indicator. -/
theorem subset_count_as_noise {n b : ℕ} (C : Finset (Fin b))
    (H : Finset (Fin n)) (w : Fin n → Fin b) :
    centeredSetCount H C w =
      ∑ j ∈ H, zcoin ((C.card:ℝ)/b) (decide (w j ∈ C)) := by
  classical
  unfold centeredSetCount zcoin
  rw [sum_sub_distrib]
  have eq : (∑ j ∈ H, if decide (w j∈C) then (1:ℝ) else 0) =
      (setHits H C w:ℝ) := by simp [setHits,sum_filter]
  rw [eq]
  simp [nsmul_eq_mul]

/-- Exact weighted marginalization: restricting an iid Boolean word
to a subset of its label domain preserves the iid law. -/
theorem iid_marginal {D : Type*} [Fintype D] [DecidableEq D]
    (S : Finset D) (p : ℝ) (G : (↥S → Bool) → ℝ) :
    (∑ s : D → Bool, iid p s * G (fun j : ↥S => s j.val)) =
      ∑ x : ↥S → Bool, iid p x * G x := by
  classical
  let R := {j : D // j ∉ S}
  let e : (↥S ⊕ R) ≃ D := Equiv.sumCompl (fun j => j ∈ S)
  let z : ((↥S → Bool) × (R → Bool)) ≃ (D → Bool) :=
    (Equiv.sumArrowEquivProdArrow (↥S) R Bool).symm.trans
      (e.arrowCongr (Equiv.refl Bool))
  rw [← z.sum_comp (fun s : D → Bool => iid p s * G (fun j : ↥S => s j.val)),
    Fintype.sum_prod_type]
  have left (x : (↥S → Bool)) (y : R → Bool) (j : ↥S) :
      z (x,y) j.val = x j := by
    simpa [z,Equiv.arrowCongr,e,Equiv.sumCompl_symm_apply_pos j]
  have right (x : (↥S → Bool)) (y : R → Bool) (j : R) :
      z (x,y) j.val = y j := by
    simpa [z,Equiv.arrowCongr,e,Equiv.sumCompl_symm_apply_neg j]
  have prod (x : (↥S → Bool)) (y : R → Bool) :
      iid p (z (x,y)) = iid p x * iid p y := by
    unfold iid
    rw [← e.prod_comp (fun j : D => coin p (z (x,y) j))]
    rw [Fintype.prod_sum_type]
    change ((∏ j : ↥S, coin p (z (x,y) j.val))*(∏ j : R, coin p (z (x,y) j.val))) = _
    simp only [left,right]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y : R → Bool, iid p y*(iid p x*G x) := by
      apply sum_congr rfl
      intro y _
      rw [prod, show (fun j : ↥S => z (x,y) j.val)=x from funext (left x y)]
      ring
    _ = (∑ y : R → Bool, iid p y)*(iid p x*G x) := by rw [sum_mul]
    _ = _ := by rw [iid_total,one_mul]

theorem iid_reindex {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e : D ≃ E) (p : ℝ) (G : (D → Bool) → ℝ) :
    (∑ s : E → Bool, iid p s * G (s ∘ e)) =
      ∑ x : D → Bool, iid p x * G x := by
  classical
  let z := e.arrowCongr (Equiv.refl Bool)
  rw [← z.sum_comp (fun s : E → Bool => iid p s * G (s ∘ e))]
  apply sum_congr rfl
  intro x _
  have eq : z x ∘ e = x := by
    funext j
    simp [z,Equiv.arrowCongr,Function.comp_def]
  rw [eq]
  congr 1
  unfold iid
  rw [← e.prod_comp (fun j : E => coin p (z x j))]
  simp [z,Equiv.arrowCongr]

end
end Vale.CompanionBiased
