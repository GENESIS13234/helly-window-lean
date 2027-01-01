import CompanionOneVertex

/-! Exact lower half of the companion's large-deviation theorem.
An exponential inequality includes the p=0 case without totalized logs. -/
namespace Vale.CompanionLarge

theorem simplex_growing_t :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (E : Set V), E.Nonempty →
      ∀ h n r t : ℕ, 0 < h → Vale.RestrictedHelly E h → 0 < n → 2 ≤ r →
        (t:ℝ) ≤ Vale.Companion.mean n r → 0 ≤ Vale.Companion.rate n r t →
        (1-Real.exp (-(c/(Vale.Companion.Q n r t)^2)*Vale.Companion.R h n r t))^h ≤
          1-Vale.windowWorst E r t n := by
  obtain ⟨c,cp,c1,C⟩ := one_vertex_growing_t
  refine ⟨c,cp,c1,?_⟩
  intro V _ _ E ne h n r t hh hel hn hr ht hJ
  have B := simplex_from_marginal E ne hh hel (by omega : 0<r)
    (c/(Vale.Companion.Q n r t)^2 * Real.exp (-Vale.Companion.rate n r t/(h:ℝ)))
    (by positivity) (fun a => C h n r t hh hn hr ht hJ a)
  unfold Vale.Companion.R
  rw [show -(c/(Vale.Companion.Q n r t)^2) *
    ((r:ℝ)*Real.exp (-Vale.Companion.rate n r t/(h:ℝ))) =
    -(r:ℝ)*(c/(Vale.Companion.Q n r t)^2 * Real.exp (-Vale.Companion.rate n r t/(h:ℝ))) by ring]
  exact B

/-- Full lower half of Theorem Helly coefficient's growing-tolerance
large-deviation inequality, with constants depending ONLY on h.
This is equivalent to the lower log inequality in the paper, including
the case p=0 interpreted as +∞ on the log side. -/
theorem finiteHellyLargeDeviation_lower_exp :
  ∀ h : ℕ, 0 < h →
    ∃ C J₀ : ℝ, 0 < C ∧ 0 < J₀ ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (E : Set V), E.Nonempty →
        Vale.RestrictedHelly E h →
        ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t:ℝ) ≤ Vale.Companion.mean n r →
          J₀ ≤ Vale.Companion.rate n r t →
          let R := Vale.Companion.R h n r t
          let Q := Vale.Companion.Q n r t
          Vale.windowWorst E r t n ≤ Real.exp (-Real.rpow Q (-C)*min R (R^h)) := by
  intro h hh
  obtain ⟨c,cp,c1,S⟩ := simplex_growing_t
  obtain ⟨d,dp,D⟩ := log_lower_min h hh
  let K := d*c^h
  let C := ((2*h+1:ℕ):ℝ)
  let J₀ := max 1 (1/K)
  have Kp : 0 < K := by positivity
  have Cp : 0 < C := by positivity
  have Jp : 0 < J₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,J₀,Cp,Jp,?_⟩
  intro V _ _ E ne hel n r t hn hr ht hJ₀
  let J := Vale.Companion.rate n r t
  let R := Vale.Companion.R h n r t
  let Q := Vale.Companion.Q n r t
  let s := c/Q^2
  let p := Vale.windowWorst E r t n
  have Jr : 0 ≤ J := Jp.le.trans hJ₀
  have Q2 : 2 ≤ Q := by dsimp [Q,Vale.Companion.Q,J]; linarith
  have Qp : 0 < Q := by linarith
  have Rpos : 0 < R := by
    unfold R Vale.Companion.R
    have : (0:ℝ) < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
    positivity
  have sp : 0 < s := by positivity
  have s1 : s ≤ 1 := by
    apply (div_le_iff₀ (pow_pos Qp _)).mpr
    nlinarith [mul_nonneg (show (0:ℝ)≤Q-1 by linarith) (show 0≤Q+1 by linarith)]
  have sc : s^h ≤ s := by
    simpa using pow_le_pow_of_le_one sp.le s1 (Nat.one_le_of_lt hh)
  have scale : s^h*min R (R^h) ≤ min (s*R) ((s*R)^h) := by
    rw [mul_min_of_nonneg _ _ (pow_nonneg sp.le _),mul_pow]
    apply min_le_min
    · exact mul_le_mul_of_nonneg_right sc Rpos.le
    · rfl
  have hQ : 1/K ≤ Q := by
    have Kj : 1/K ≤ J := (le_max_right _ _).trans hJ₀
    dsimp [Q,Vale.Companion.Q,J]
    linarith
  have hK : Q⁻¹ ≤ K := by
    have A := (div_le_iff₀ Kp).mp hQ
    rw [inv_eq_one_div]
    exact (div_le_iff₀ Qp).mpr (by linarith)
  have coeff : Real.rpow Q (-C) ≤ d*s^h := by
    change Q ^ (-C) ≤ d * s^h
    rw [Real.rpow_neg Qp.le]
    dsimp [C]
    rw [Real.rpow_natCast, pow_succ, mul_inv, pow_mul]
    have Z : (0:ℝ) ≤ ((Q^2)^h)⁻¹ := by positivity
    have H := mul_le_mul_of_nonneg_left hK Z
    dsimp [s,K]
    rw [show d*(c/Q^2)^h = ((Q^2)^h)⁻¹*(d*c^h) by rw [div_pow]; ring]
    exact H
  let z := min R (R^h)
  have zn : 0 ≤ z := le_min Rpos.le (pow_nonneg Rpos.le _)
  by_cases pp : 0 < p
  · have fail := S V E ne h n r t hh hel (by omega) hr ht Jr
    change (1-Real.exp (-s*R))^h ≤ 1-p at fail
    have D1 := D (s*R) p (mul_nonneg sp.le Rpos.le) pp (by simpa [neg_mul] using fail)
    have logbd : Real.rpow Q (-C)*z ≤ -Real.log p := by
      calc
        _ ≤ (d*s^h)*z := mul_le_mul_of_nonneg_right coeff zn
        _ = d*(s^h*z) := by ring
        _ ≤ d*min (s*R) ((s*R)^h) := mul_le_mul_of_nonneg_left scale dp.le
        _ ≤ _ := D1
    change p ≤ Real.exp (-Real.rpow Q (-C)*z)
    rw [← Real.exp_log pp]
    exact Real.exp_le_exp.mpr (by linarith)
  · change p ≤ Real.exp (-Real.rpow Q (-C)*z)
    exact (le_of_not_gt pp).trans (Real.exp_pos _).le

/-- Exact paper lower bound on -log p in the positive-p case. The separate
exponential theorem covers p=0, so the positivity premise here is merely
the convention for real logarithms, not a weakened target. -/
theorem finiteHellyLargeDeviation_lower_log :
  ∀ h : ℕ, 0 < h →
    ∃ C J₀ : ℝ, 0 < C ∧ 0 < J₀ ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (E : Set V), E.Nonempty →
        Vale.RestrictedHelly E h →
        ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t:ℝ) ≤ Vale.Companion.mean n r →
          J₀ ≤ Vale.Companion.rate n r t →
          let R := Vale.Companion.R h n r t
          let Q := Vale.Companion.Q n r t
          0 < Vale.windowWorst E r t n →
          Real.rpow Q (-C)*min R (R^h) ≤ -Real.log (Vale.windowWorst E r t n) := by
  intro h hh
  obtain ⟨C,J₀,Cp,Jp,H⟩ := finiteHellyLargeDeviation_lower_exp h hh
  refine ⟨C,J₀,Cp,Jp,?_⟩
  intro V _ _ E ne hel n r t hn hr ht hJ
  dsimp
  intro pp
  have B := H V E ne hel n r t hn hr ht hJ
  dsimp at B
  have l := Real.log_le_log pp B
  rw [Real.log_exp] at l
  linarith

end Vale.CompanionLarge
