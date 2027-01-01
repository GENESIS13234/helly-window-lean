import PartialColorCounting
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- A low average coding length yields many signings with bounded cost.
This is a direct finite Markov estimate, not Shannon entropy. -/
theorem many_low_cost_signs {n:ℕ} (cost:(Fin n→Bool)→ℝ)
    (hc:∀ u,0≤cost u) (L:ℝ) (hL:0<L)
    (hav : (∑ u:Fin n→Bool,cost u) ≤ L * (2:ℝ)^n / 2) :
    (2:ℝ)^n/2 ≤ (((univ:Finset (Fin n→Bool)).filter (fun u=>cost u≤L)).card:ℝ) := by
  classical
  let G := (univ:Finset (Fin n→Bool)).filter (fun u=>cost u≤L)
  let B := (univ:Finset (Fin n→Bool)).filter (fun u=>¬cost u≤L)
  have hbc : L*(B.card:ℝ) ≤ L*(2:ℝ)^n/2 := by
    calc
      _ = ∑ u∈B,L := by simp [mul_comm]
      _ ≤ ∑ u∈B,cost u := by
        apply sum_le_sum
        intro u hu
        exact le_of_lt (lt_of_not_ge (mem_filter.mp hu).2)
      _ ≤ ∑ u:Fin n→Bool,cost u :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hc u)
      _ ≤ _ := hav
  have hbn : (B.card:ℝ)≤(2:ℝ)^n/2 := by
    apply le_of_mul_le_mul_left _ hL
    linarith
  have hcard : G.card+B.card=2^n := by
    dsimp [G,B]
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hcardR : (G.card:ℝ)+(B.card:ℝ)=(2:ℝ)^n := by exact_mod_cast hcard
  linarith

/-- Numerical gap between the cube size and the product of the code
capacity and a radius-n/4 Hamming ball, for n≥20. -/
theorem code_capacity_gap {n:ℕ} (hn:20≤n) :
    (21/20:ℝ)^n*(9/5:ℝ)^n < (2:ℝ)^n/2 := by
  have hb : (189/200:ℝ)^n ≤ (189/200:ℝ)^20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hb' : (189/200:ℝ)^n < 1/2 := hb.trans_lt (by norm_num)
  have hw := mul_lt_mul_of_pos_right hb' (show (0:ℝ)<(2:ℝ)^n by positivity)
  calc
    _ = (189/200:ℝ)^n * (2:ℝ)^n := by
      rw [←mul_pow,←mul_pow]
      norm_num
    _ < _ := by linarith

/-- Finite code-weight collision theorem replacing the entropy collision
step of deterministic partial coloring. If the average code length
is≤(n/2) log(21/20), there is a code collision at Hamming distance>n/4.
No abstract entropy axioms are used. -/
theorem low_length_distant_collision {n:ℕ} (hn:20≤n)
    {β:Type*} [DecidableEq β] (code:(Fin n→Bool)→β)
    (p:β→ℝ) (cost:(Fin n→Bool)→ℝ)
    (hnon:∀ u,0≤cost u) (hp:∀ b,0≤p b)
    (hc:∀ u,Real.exp (-cost u)≤p (code u))
    (hnorm : ∑ b∈(univ:Finset (Fin n→Bool)).image code,p b≤1)
    (hav : (∑ u:Fin n→Bool,cost u) ≤
      ((n:ℝ)*Real.log (21/20))*(2:ℝ)^n/2) :
    ∃ u v :Fin n→Bool, code u=code v ∧ n/4 < signDist u v := by
  classical
  let L : ℝ := (n:ℝ)*Real.log (21/20)
  have hL : 0<L := mul_pos (by exact_mod_cast (show 0<n by omega))
    (Real.log_pos (by norm_num))
  let G := (univ:Finset (Fin n→Bool)).filter (fun u=>cost u≤L)
  have hg : (2:ℝ)^n/2≤(G.card:ℝ) := many_low_cost_signs cost hnon L hL hav
  have hnormG : ∑ b∈G.image code,p b≤1 :=
    (sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ _)) (fun b _ _=>hp b)).trans hnorm
  have hlow : ∀ b∈G.image code,Real.exp (-L)≤p b := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have h := (mem_filter.mp hu).2
    exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans (hc u)
  have hcard := code_card_le_exp (G.image code) p L hnormG hlow
  have hLexp : Real.exp L=(21/20:ℝ)^n := by
    dsimp [L]
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<21/20)]
  rw [hLexp] at hcard
  have hg' : ((G.image code).card:ℝ)*(9/5:ℝ)^n < G.card :=
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt (code_capacity_gap hn)).trans_le hg
  obtain ⟨u,_,v,_,he,hd⟩ := distant_code_collision G code hg'
  exact ⟨u,v,he,hd⟩

end
end Vale.CompanionSmall
