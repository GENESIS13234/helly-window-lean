import Vale.WindowLog
import Vale.WindowBlockScale
import Vale.WindowMenuIndex

/-! A result about the actual worst success probability, rather than a
probability of satisfying a surrogate test family. The maximizing failure
configuration exists by finite word counting and is allowed to depend on n. -/
namespace Vale.WindowSuccess
open Finset WindowUpper WindowBlockScale WindowMenuIndex WindowLog
noncomputable section

/-- Assemble the actual worst-success tail from the two geometric results.
Neither an upper tail nor any lower bound on the success probability is an
input. Constants are selected before n,r,V,E or their labelled points. -/
theorem successFromGeometry (tests : WindowTheorem3Target) (short : ShortLibraries)
    (h t : ℕ) (hh : 0 < h) :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
        (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ r n : ℕ, 2 ≤ r → M ≤ (n:ℝ)/r →
        0 < windowWorst E r t n ∧ -Real.log (windowWorst E r t n) ≤ K * windowRate h t r n := by
  classical
  obtain ⟨M₁,C,c,hM₁,hC,hc,menus⟩ := menusFromGeometry tests short h t hh
  let K := costK t C c
  have Kp : 0 < K := costK_pos t C hc
  obtain ⟨κ,hκ,small,_⟩ := choose_kappa K 0 Kp.le (le_refl _)
  obtain ⟨M₂,hM₂,blockSpec⟩ := block_choice h t hh κ ((C:ℝ)+1) hκ (by positivity)
  let K' := max (2*K) (4*Real.log 2/κ)
  have K'p : 0 < K' := lt_of_lt_of_le (by positivity : 0 < 2*K) (le_max_left _ _)
  refine ⟨max M₁ M₂,K',lt_of_lt_of_le (zero_lt_one.trans hM₁) (le_max_left _ _),K'p,?_⟩
  intro V _ _ _ E ne helly r n hr hM
  let m := (n:ℝ)/r
  let b := block h t κ m
  have hrp : 0 < r := by omega
  have hm : 1 ≤ m := hM₁.le.trans ((le_max_left _ _).trans hM)
  apply worst_transfer E t ne hrp
  intro P
  have menu := menus V E ne helly r n hr ((le_max_left _ _).trans hM) P
  obtain ⟨B,full,card,cost,safe⟩ := packMenus P hh hc hm menu
  obtain ⟨b₂,bsize,lo,hi⟩ := blockSpec m ((le_max_right _ _).trans hM)
  have bpos : 0 < b := (by omega : 0 < 2).trans_le b₂
  have scale : 400*(m*(Fintype.card B.idx:ℝ)) ≤ (b:ℝ) := by
    calc
      _ ≤ 400*(m*(((C:ℝ)+1)*(2+m))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left card (zero_le_one.trans hm)
      _ = 400*m*((C:ℝ)+1)*(2+m) := by ring
      _ ≤ _ := bsize
  have qp : 0 < unitRate h t m := by
    unfold unitRate; have : 0 < m := zero_lt_one.trans_le hm; positivity
  have final := fixed_tests_tail B.full B.T B.k full hrp bpos m (unitRate h t m) κ K
    hm rfl qp hκ Kp.le small lo hi scale cost (fun w => ¬WindowFail E t P w) safe
  have rate : (r:ℝ)*unitRate h t m = windowRate h t r n := by
    unfold unitRate windowRate; dsimp [m]; ring
  have same (w : Fin n → Fin r) :
      (@ite ℝ (¬WindowFail E t P w) (Classical.propDecidable _) 1 0) =
      (@ite ℝ (¬WindowFail E t P w) (@instDecidableNot _ (Classical.propDecidable _)) 1 0) := by
    by_cases hb : WindowFail E t P w <;> simp [hb]
  simpa only [rate, same, K'] using final

end
end Vale.WindowSuccess

