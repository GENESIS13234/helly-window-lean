import CompanionScoreLeaf
import CompanionGroup

/-! Exact rare-success reduction to uniform local split and one-colour
tail estimates on common restrictions of the true union-cap trace family. -/
namespace Vale.CompanionLarge
open Finset Vale.WindowLog Vale.WindowUpper Vale.CompanionUpper
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

theorem full_mem_unionTraces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n h : ℕ} {E : Set V} (P : Fin n → ↥E) (hh : 0 < h) :
    univ ∈ unionTraces P h := by
  classical
  let z : Cap V := (0,-1)
  unfold unionTraces
  refine mem_filter.mpr ⟨mem_univ _,{z},by simpa using Nat.one_le_of_lt hh,?_⟩
  simp only [Finset.singleton_biUnion]
  ext j
  rw [mem_capTrace]
  simp [z]

/-- Genuine local statistical interface for the tree: all original
traces are restricted to ONE common set of labels. -/
def UniformSplitNoise {n : ℕ} (F : Finset (Finset (Fin n))) (m A : ℝ) (b : ℕ) : Prop :=
  ∀ (l : ℕ), b ≤ l → ∀ S : Finset (Fin n),
    m*(l:ℝ)/2 ≤ (S.card:ℝ) → (S.card:ℝ) ≤ 2*m*(l:ℝ) →
    ∀ q : ℕ, q ≤ l →
    let p := (q:ℝ)/(l:ℝ)
    (1/2:ℝ) ≤ ∑ s : Fin n → Bool, if
      ∀ H ∈ F, |∑ a ∈ H∩S, zcoin p (s a)| ≤ 2*A*Real.sqrt (l:ℝ)
      then iid p s else 0

/-- Actual local one-colour tail on the same restricted trace family.
The probability is averaged over n original labels; labels outside S
are unused and hence can equivalently be marginalized exactly. -/
def UniformBlockScoreTail {n : ℕ} (F : Finset (Finset (Fin n)))
    (m lam u K : ℝ) (b r : ℕ) : Prop :=
  ∀ (l : ℕ), b ≤ l → l < 2*b → l ≤ r → ∀ S : Finset (Fin n),
    m*(l:ℝ)/2 ≤ (S.card:ℝ) → (S.card:ℝ) ≤ 2*m*(l:ℝ) →
    ∀ c : Fin l, avg (fun w : Fin n → Fin l =>
      if ∃ H ∈ F, u ≤ score (H∩S) c w lam then (1:ℝ) else 0) ≤ K

/-- Root score guard implies genuine tolerant success. -/
theorem groupedScore_guard {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (w : Fin n → Fin r) {lam g : ℝ}
    (hl : 0 ≤ lam) (he : 0 ≤ eta (r:ℝ) lam) (hg : 0 ≤ g)
    (gap : (h:ℝ)*g < eta (r:ℝ) lam*((n:ℝ)/r)-lam*t)
    (good : ∀ H ∈ unionTraces P h, ∀ c : Fin r, score H c w lam < g) :
    ¬WindowFail E t P w := by
  intro fail
  obtain ⟨C,F,csz,fmem,H⟩ := groupedFailureScore E helly P w fail lam hl he
  have upper : (∑ c ∈ C,score (F c) c w lam) ≤ (h:ℝ)*g := by
    calc
      _ ≤ ∑ _c ∈ C,g := sum_le_sum (fun c hc => (good (F c) (fmem c hc) c).le)
      _ = (C.card:ℝ)*g := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr csz) hg
  linarith

/-- Rare success of an actual placement, conditional on exactly the
two local statistical estimates still used in the companion proof.
No trace-count factor, upper bound on m, or fixed-t restriction occurs. -/
theorem finiteHelly_rareFromLocal {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h n r t b : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (hh : 0 < h) (hb : 2 ≤ b) (hbr : b ≤ r)
    (m A lam g Δ K : ℝ) (hm : 0 < m) (hA : 0 ≤ A)
    (hmEq : (n:ℝ)/(r:ℝ)=m) (hlam : 0 < lam)
    (hg : 0 ≤ g) (hΔ : 0 ≤ Δ) (hK : 0 ≤ K)
    (gap : (h:ℝ)*g < eta (r:ℝ) lam*m-lam*t)
    (size : 40*A ≤ m*Real.sqrt (b:ℝ))
    (drift : 20*A*eta (r:ℝ) lam ≤ Δ*Real.sqrt (b:ℝ))
    (small : (2*(b:ℝ))*K ≤ 1/2)
    (noise : UniformSplitNoise (unionTraces P h) m A b)
    (tail : UniformBlockScoreTail (unionTraces P h) m lam (g-Δ) K b r) :
    let p := uniformAvg (fun w : Fin n → Fin r => if ¬WindowFail E t P w then (1:ℝ) else 0)
    0 < p ∧ -Real.log p ≤ 2*Real.log 2*(r:ℝ)/b := by
  classical
  let F := unionTraces P h
  let I := ↥(activeTraces F r lam g)
  let T : I → Finset (Fin n) := activeTest
  let k : I → ℕ := activeBudget
  have hr : 2 ≤ r := hb.trans hbr
  have he : 0 ≤ eta (r:ℝ) lam :=
    (eta_bounds (by exact_mod_cast hr) hlam.le).1
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast Nat.one_le_of_lt hh
  have fullActive : (univ : Finset (Fin n)) ∈ activeTraces F r lam g := by
    apply mem_filter.mpr
    refine ⟨full_mem_unionTraces P hh,?_⟩
    have H := mul_le_mul_of_nonneg_right hh' hg
    have ht := mul_nonneg hlam.le (Nat.cast_nonneg t)
    simp only [card_univ,Fintype.card_fin,mul_div_assoc]
    rw [hmEq]
    linarith only [H,ht,gap]
  let i₀ : I := ⟨univ,fullActive⟩
  have hfull : T i₀ = univ := rfl
  have noise' : ∀ (l : ℕ), b ≤ l → ∀ U : I → Finset (Fin n),
      SharedRestriction T U →
      m*(l:ℝ)/2 ≤ ((U i₀).card:ℝ) → ((U i₀).card:ℝ) ≤ 2*m*(l:ℝ) →
      ∀ q : ℕ, q ≤ l →
      let p := (q:ℝ)/(l:ℝ)
      (1/2:ℝ) ≤ ∑ s : Fin n → Bool, if
        ∀ i, |∑ a ∈ U i, zcoin p (s a)| ≤ 2*A*Real.sqrt (l:ℝ)
        then iid p s else 0 := by
    intro l hbl U restr lo hi q hq
    obtain ⟨S,eq⟩ := restr
    have eqfull : U i₀ = S := by rw [eq,hfull,univ_inter]
    rw [eqfull] at lo hi
    have H := noise l hbl S lo hi q hq
    dsimp only at H ⊢
    apply H.trans
    apply sum_le_sum
    intro s _
    change (if ∀ H ∈ F, |∑ a ∈ H∩S, zcoin ((q:ℝ)/(l:ℝ)) (s a)| ≤ 2*A*Real.sqrt (l:ℝ) then iid ((q:ℝ)/(l:ℝ)) s else 0) ≤
      (if ∀ i, |∑ a ∈ U i, zcoin ((q:ℝ)/(l:ℝ)) (s a)| ≤ 2*A*Real.sqrt (l:ℝ) then iid ((q:ℝ)/(l:ℝ)) s else 0)
    by_cases g' : ∀ H ∈ F, |∑ a ∈ H∩S, zcoin ((q:ℝ)/(l:ℝ)) (s a)| ≤
        2*A*Real.sqrt (l:ℝ)
    · have G : ∀ i, |∑ a ∈ U i, zcoin ((q:ℝ)/(l:ℝ)) (s a)| ≤ 2*A*Real.sqrt (l:ℝ) := by
        intro i
        rw [eq]
        exact g' i.val (mem_filter.mp i.property).1
      rw [if_pos g',if_pos G]
    · rw [if_neg g']
      split_ifs
      · apply Finset.prod_nonneg
        intro j _
        have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
        have pq : (q:ℝ)/(l:ℝ) ≤ 1 := (div_le_iff₀ lp).mpr (by simpa using (Nat.cast_le.mpr hq : (q:ℝ)≤l))
        cases h : s j <;> simp [coin,h,sub_nonneg.mpr pq] <;> positivity
      · rfl
  have terminal : ∀ (l : ℕ), b ≤ l → l < 2*b → l ≤ r → ∀ U : I → Finset (Fin n),
      SharedRestriction T U →
      (∀ i, |((U i).card:ℝ)-(l:ℝ)*(((T i).card:ℝ)/r)| ≤ 20*A*Real.sqrt (l:ℝ)) →
      (1/2:ℝ) ≤ satMass (Fin l) U k := by
    intro l hbl hlu hlr U restr close
    obtain ⟨S,eq⟩ := restr
    have eqfull : U i₀ = S := by rw [eq,hfull,univ_inter]
    have pop := uniform_tree_population hm.le (Nat.cast_nonneg b)
      (Nat.cast_le.mpr hbl) size (show |((U i₀).card:ℝ)-(l:ℝ)*m| ≤
        20*A*Real.sqrt (l:ℝ) by simpa [hfull,hmEq] using close i₀)
    rw [eqfull] at pop
    have hl : 0 < l := by omega
    have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
    let κ (i : I) := eta (r:ℝ) lam * ((T i).card:ℝ)/r
    have act (i : I) : g ≤ κ i := (mem_filter.mp i.property).2
    have shift (i : I) : κ i ≤ eta (l:ℝ) lam*((U i).card:ℝ)/l+Δ := by
      have H := score_drift_bound lp (Nat.cast_nonneg b) (Nat.cast_le.mpr hbl)
        (Nat.cast_nonneg (U i).card) he
        (eta_antitone (by exact_mod_cast (show 2≤l by omega)) (Nat.cast_le.mpr hlr) hlam.le)
        hΔ drift (close i)
      simpa only [κ,mul_div_assoc] using H
    have tails (c : Fin l) : avg (fun w : Fin n → Fin l =>
        if ∃ i, g-Δ ≤ score (U i) c w lam then (1:ℝ) else 0) ≤ K := by
      apply le_trans _ (tail l hbl hlu hlr S pop.1 pop.2 c)
      unfold avg
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro w _
      change (if ∃ i, g-Δ ≤ score (U i) c w lam then (1:ℝ) else 0) ≤
        (if ∃ H ∈ F, g-Δ ≤ score (H∩S) c w lam then (1:ℝ) else 0)
      by_cases h : ∃ i, g-Δ ≤ score (U i) c w lam
      · have had := h
        obtain ⟨i,hi⟩ := h
        have H : ∃ H ∈ F, g-Δ ≤ score (H∩S) c w lam := by
          refine ⟨i.val,(mem_filter.mp i.property).1,?_⟩
          rw [eq] at hi
          exact hi
        rw [if_pos had,if_pos H]
      · rw [if_neg h]
        split_ifs <;> norm_num
    have ls : (l:ℝ)*K ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlu.le : (l:ℝ)≤2*(b:ℝ)) hK).trans small
    exact terminal_from_score_tail U κ hl hlam act hK shift tails ls
  obtain ⟨satPos,satLog⟩ := uniform_tests_log i₀ T k hfull (by omega) hbr m A hm hA hmEq size noise' terminal
  let p := uniformAvg (fun w : Fin n → Fin r => if ¬WindowFail E t P w then (1:ℝ) else 0)
  have sub : satMass (Fin r) T k ≤ p := by
    unfold satMass p uniformAvg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro w _
    by_cases H : Sat T k w
    · have good := (active_sat_iff F hlam w).mp H
      have success := groupedScore_guard E helly P w hlam.le he hg (by rwa [hmEq]) good
      simp [H,success]
    · simp [H]
      split_ifs <;> norm_num
  exact ⟨satPos.trans_le sub,(neg_le_neg (Real.log_le_log satPos sub)).trans satLog⟩

end
end Vale.CompanionLarge
