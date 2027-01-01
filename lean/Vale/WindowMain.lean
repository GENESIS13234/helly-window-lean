import Vale.WindowAggregate
import Vale.WindowAffine
import Vale.WindowInner
import Vale.WindowAsymptotic
import Vale.WindowLower

namespace Vale
open Finset
noncomputable section

/-- Convert the verified one-sided approximation to the exact real scale
used by the forest. Constants do not depend on the input or ambient E. -/
theorem windowUniformInner (d : ℕ) : WindowAggregate.UniformInner d := by
  classical
  intro q hq
  obtain ⟨k,hk⟩ := exists_nat_gt q
  have kp : 0 < k := by exact_mod_cast hq.trans hk
  obtain ⟨C,good⟩ := WindowInner.halfspaceInnerLibrary.{0} d k kp
  refine ⟨C+1,by omega,?_⟩
  intro V _ _ _ hd E N P U hU
  obtain ⟨L,hL,all⟩ := good hd (fun l => (P l).val) U
  refine ⟨L,hL.trans (Nat.le_succ _),?_⟩
  intro A hA
  obtain ⟨g,b,cap⟩ := hA
  obtain ⟨X,hX,hs,he⟩ := all g b
  have eq : U.filter (fun l => A (P l).val) =
      U.filter (fun l => b < g (P l).val) := by
    ext a
    simp only [mem_filter, cap _ (P a).property]
  rw [eq]
  refine ⟨X,hX,hs,?_⟩
  have real : (k:ℝ)*((U.filter (fun l => b < g (P l).val) \ X).card:ℝ) ≤ U.card := by
    exact_mod_cast he
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)] at real
  exact (mul_le_mul_of_nonneg_right hk.le
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hs)))).trans real

/-- Main Theorem 3 of the sharp-transition-window paper, without a
dimension restriction on the ambient real vector space. -/
theorem windowTheorem3 : WindowTheorem3Target := by
  intro h hh
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  obtain ⟨C,c,cp,menus⟩ := WindowAggregate.boundedTests d (windowUniformInner d)
  refine ⟨C,c,cp,?_⟩
  intro V _ _ _ E hn hhelly N hN P b ε mass lower ep e1
  apply WindowAffine.liftMenus E hn hhelly P
  intro W _ _ _ G gn gh gd P'
  exact menus W (by omega) G gn gh N hN P' b ε mass lower ep e1

end
end Vale
