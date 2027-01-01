import SharpPartial
import PartialFull
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- The sharp deterministic partial coloring oracle, with the exact
exponent of the original companion theorem and all repeated placements. -/
theorem sharp_partial_color_oracle (d:ℕ) (hd:2≤d) :
    ∃ H:ℝ,0<H ∧ PartialColorOracle d H := by
  classical
  obtain ⟨K,hK,HP⟩ := sharp_partial_at_scale d hd
  obtain ⟨H,hH,n₀,hn₀,HC⟩ := choose_central_scale d hd K hK
  let C : ℝ := 8*H+(n₀:ℝ)+1
  refine ⟨C,by positivity,?_⟩
  intro n hn P
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hpow : 1≤Real.rpow (n:ℝ) (Vale.Companion.alpha d) :=
    Real.one_le_rpow hn1 (alpha_positive d hd).le
  by_cases hlarge : n₀≤n
  · obtain ⟨j,hj,hwidth⟩ := HC n hlarge
    obtain ⟨v,hv,hs,htrace⟩ := HP n (hn₀.trans hlarge) j hj (fun i=>(P i).val)
    refine ⟨v,hv,hs,?_⟩
    intro g b
    calc
      _ ≤ 8*Real.sqrt n/(4:ℝ)^j := htrace g b
      _ ≤ (8*H)*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
        have h := mul_le_mul_of_nonneg_left hwidth (by norm_num : (0:ℝ)≤8)
        change 8*Real.sqrt (n:ℝ)/(4:ℝ)^j≤(8*H)*((n:ℝ)^(Vale.Companion.alpha d))
        change 8*(Real.sqrt (n:ℝ)/(4:ℝ)^j)≤8*(H*((n:ℝ)^(Vale.Companion.alpha d))) at h
        convert h using 1 <;> ring
      _ ≤ C*Real.rpow (n:ℝ) (Vale.Companion.alpha d) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [Nat.cast_nonneg (α:=ℝ) n₀]) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · let v : Fin n→ℝ := fun _=>1
    refine ⟨v,by intro i; simp [v],by simp [v],?_⟩
    intro g b
    have hcard : (Trace P g b).card≤n := by
      exact (card_le_univ _).trans (by simp)
    have hcardR : ((Trace P g b).card:ℝ)≤n := by exact_mod_cast hcard
    have hsmall : (n:ℝ)≤n₀ := by exact_mod_cast (show n≤n₀ by omega)
    have hc : (n₀:ℝ)≤C := by dsimp [C]; linarith
    calc
      _ = ((Trace P g b).card:ℝ) := by simp [v]
      _ ≤ C := hcardR.trans (hsmall.trans hc)
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤C by positivity) (show 0≤Real.rpow (n:ℝ) (Vale.Companion.alpha d)-1 by linarith)]

theorem sharp_full_color_oracle (d:ℕ) (hd:2≤d) :
    ∃ K:ℝ,0<K ∧ FullColorOracle d K := by
  obtain ⟨H,hH,Hpartial⟩ := sharp_partial_color_oracle d hd
  exact partial_to_full hd hH Hpartial

end
end Vale.CompanionSmall
