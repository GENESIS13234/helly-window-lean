import Vale.WindowMain
import Vale.WindowShort
import Vale.WindowSuccess

namespace Vale

/-- The actual worst-success upper-failure estimate, with no geometric
hypothesis beyond the original least restricted Helly number. -/
theorem windowUpper (h t : ℕ) (hh : 0 < h) :
  ∃ m₀ K : ℝ, 0 < m₀ ∧ 0 < K ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (E : Set V), E.Nonempty → RestrictedHelly E h →
    ∀ r n : ℕ, 2 ≤ r → m₀ ≤ (n:ℝ)/r →
      1-windowWorst E r t n ≤ K * windowRate h t r n :=
  WindowUpper.upperFromGeometry windowTheorem3 WindowShort.shortLibraries h t hh

/-- Main Theorem 1: second-order location and two-quantile width,
unconditionally from the two actual failure-tail estimates. -/
theorem windowTheorem1 : WindowTheorem1Target := by
  apply windowTheorem1_of_failure_bounds
  · intro h t hh
    obtain ⟨m,C,hm,hC,up⟩ := windowUpper h t hh
    exact ⟨m,C,hC,up⟩
  · intro h t hh
    obtain ⟨m,c,hm,hc,lo⟩ := WindowLower.windowWorst_lower h t hh
    exact ⟨m,c,hc,fun V _ _ _ E ne helly r n hr mn mr => lo E ne helly r n hr mn mr⟩

/-- Main Theorem 2, including positivity, both tail bounds and the full
rare-success rate. Every input is discharged by an actual theorem. -/
theorem windowTheorem2 : WindowTheorem2Target := by
  apply windowTheorem2_of_three
  intro h t hh
  obtain ⟨U, A, hu, ha, up⟩ := windowUpper h t hh
  obtain ⟨L, c, hl, hc, lo⟩ := WindowLower.windowWorst_lower h t hh
  obtain ⟨S, B, hs, hb, suc⟩ :=
    WindowSuccess.successFromGeometry windowTheorem3 WindowShort.shortLibraries h t hh
  refine ⟨max (max U L) S, max A B, c,
    hu.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    ha.trans_le (le_max_left _ _), hc, ?_⟩
  intro V _ _ _ E ne helly r n hr hm
  have hU := (le_max_left U L).trans ((le_max_left (max U L) S).trans hm)
  have hL := (le_max_right U L).trans ((le_max_left (max U L) S).trans hm)
  have hS := (le_max_right (max U L) S).trans hm
  have posR : 0 ≤ windowRate h t r n := by
    unfold windowRate
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r)
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg r)) _))
      (Real.exp_pos _).le
  obtain ⟨p,logbd⟩ := suc V E ne helly r n hr hS
  refine ⟨p,(up V E ne helly r n hr hU).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) posR),
      logbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) posR),
      fun mr => lo E ne helly r n hr hL mr⟩

/-- The three main statements simultaneously, with no residual premise. -/
theorem sharpTransitionWindow :
    WindowTheorem1Target ∧ WindowTheorem2Target ∧ WindowTheorem3Target :=
  ⟨windowTheorem1,windowTheorem2,windowTheorem3⟩

end Vale
