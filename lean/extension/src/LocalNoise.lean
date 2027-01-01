import ScaledTree
import CompanionSplitNoise
import SharpGrowth

namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionLarge Vale.CompanionBiased Vale.CompanionPacking
open scoped Classical
noncomputable section

/-- This is the single local statistical premise still to be discharged by
the independent biased-many-colourings proof. Its scale z≥1 is common to
the entire tree, and every rational split uses its actual Bernoulli law. -/
def UniformBiasedTraceMass (d : ℕ) (Q C B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ P : Fin n→Vale.Companion.Point d, ∀ z:ℝ, 1≤z → Q*z≤n →
    ∀ l : ℕ, 0<l → ∀ q : ℕ, q≤l →
    Real.exp (-C*z) ≤ ∑ w : Fin n→Bool, if
      ∀ T∈halfspaceFamily P,
        |∑ j∈T,zcoin ((q:ℝ)/l) (w j)|≤B*Real.sqrt n/Real.rpow z (1/(2*(d:ℝ)))
      then iid ((q:ℝ)/l) w else 0

theorem weighted_event_mono {W : Type*} [Fintype W] (f:W→ℝ) (hf:∀ w,0≤f w)
    (G H:W→Prop) [DecidablePred G] [DecidablePred H] (imp:∀ w,G w→H w) :
    (∑ w,if G w then f w else 0)≤∑ w,if H w then f w else 0 := by
  classical
  apply sum_le_sum
  intro w _
  by_cases g:G w
  · simp [g,imp w g]
  · by_cases h:H w <;> simp [g,h,hf w]

theorem iid_nonneg_here {W:Type*} [Fintype W] (p:ℝ) (hp:0≤p) (hp1:p≤1)
    (w:W→Bool) : 0 ≤ Vale.WindowLog.iid p w := by
  unfold iid
  exact prod_nonneg fun i _=>by cases h:w i <;> simp [coin,h,hp,hp1]

/-- Restrict the common label subset, apply the local oracle at its own
population, and marginalize exactly using the original product law. -/
theorem restricted_biased_mass {d n:ℕ} {Q C B z:ℝ}
    (oracle:UniformBiasedTraceMass d Q C B) (hz:1≤z)
    (P:Fin n→Vale.Companion.Point d)
    (S:Finset (Fin n)) (size:Q*z≤(S.card:ℝ))
    (l:ℕ) (hl:0<l) (q:ℕ) (hq:q≤l) :
    Real.exp (-C*z) ≤ ∑ w:Fin n→Bool, if
      ∀ T∈halfspaceFamily P,
        |∑ j∈T∩S,zcoin ((q:ℝ)/l) (w j)|≤B*Real.sqrt S.card/Real.rpow z (1/(2*(d:ℝ)))
      then iid ((q:ℝ)/l) w else 0 := by
  classical
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin S.card→Fin n := fun j=>(e j).val
  let p := (q:ℝ)/l
  let F := halfspaceFamily P
  let E := B*Real.sqrt S.card/Real.rpow z (1/(2*(d:ℝ)))
  have hp : 0≤p := by dsimp [p]; positivity
  have hp1 : p≤1 := (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr (by simpa using (Nat.cast_le.mpr hq:(q:ℝ)≤l))
  have h := oracle S.card (P∘f) z hz size l hl q hq
  calc
    _ ≤ ∑ w:Fin S.card→Bool, if ∀ T∈halfspaceFamily (P∘f), |∑ j∈T,zcoin p (w j)|≤E then iid p w else 0 := h
    _ ≤ ∑ w:Fin S.card→Bool, if ∀ T∈F, |∑ j∈pull f T,zcoin p (w j)|≤E then iid p w else 0 := by
      refine weighted_event_mono (iid p) (iid_nonneg_here p hp hp1)
        (fun w => ∀ T∈halfspaceFamily (P∘f), |∑ j∈T,zcoin p (w j)|≤E)
        (fun w => ∀ T∈F, |∑ j∈pull f T,zcoin p (w j)|≤E) ?_
      intro w hw T ht
      exact hw _ (halfspace_pull P f (mem_image_of_mem _ ht))
    _ = ∑ w:Fin S.card→Bool, iid p w*(if ∀ T∈F, |∑ j∈pull f T,zcoin p (w j)|≤E then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro w _
      split_ifs <;> simp
    _ = _ := iid_pull_event_eq F S e p E

set_option maxHeartbeats 800000 in
/-- Uniform probability for each actual node restriction, where the
population is controlled by the root full trace. -/
theorem uniform_tree_noise {d n : ℕ} {Q C B z m : ℝ}
    (hB:0≤B) (hm:0<m) (hz:1≤z) (scale:Q*z≤m/2)
    (oracle:UniformBiasedTraceMass d Q C B)
    (P:Fin n→Vale.Companion.Point d)
    {I:Type*} [Fintype I] (i₀:I) (root:I→Finset (Fin n))
    (hfull:root i₀=univ) (hroot:∀ i,root i∈halfspaceFamily P)
    (l:ℕ) (hl:1≤l) (T:I→Finset (Fin n)) (restr:SharedRestriction root T)
    (poplo:m*(l:ℝ)/2≤((T i₀).card:ℝ))
    (pophi:((T i₀).card:ℝ)≤2*m*(l:ℝ))
    (q:ℕ) (hq:q≤l) :
    let p := (q:ℝ)/l
    Real.exp (-C*z) ≤ ∑ w:Fin n→Bool, if
      ∀ i, |∑ j∈T i,zcoin p (w j)|≤
        2*(B*Real.sqrt m/Real.rpow z (1/(2*(d:ℝ))))*Real.sqrt l
      then iid p w else 0 := by
  classical
  dsimp only
  obtain ⟨S,he⟩ := restr
  have eq : T i₀=S := by rw [he,hfull,univ_inter]
  have l1 : (1:ℝ)≤l := by exact_mod_cast hl
  have sq : Q*z≤(S.card:ℝ) := by
    rw [eq] at poplo
    exact scale.trans ((by linarith [mul_le_mul_of_nonneg_left l1 hm.le]:m/2≤m*(l:ℝ)/2).trans poplo)
  let p := (q:ℝ)/l
  have hp : 0≤p := by dsimp [p]; positivity
  have hp1 : p≤1 := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0<l))).mpr (by simpa using (Nat.cast_le.mpr hq:(q:ℝ)≤l))
  have sz : Real.sqrt S.card≤2*Real.sqrt m*Real.sqrt l := by
    rw [eq] at pophi
    calc
      _ ≤ Real.sqrt (2*m*(l:ℝ)) := Real.sqrt_le_sqrt pophi
      _ = Real.sqrt 2*Real.sqrt m*Real.sqrt l := by rw [Real.sqrt_mul (by positivity:0≤2*m),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]) (Real.sqrt_nonneg m)) (Real.sqrt_nonneg _)
  have rad : B*Real.sqrt S.card/Real.rpow z (1/(2*(d:ℝ)))≤
      2*(B*Real.sqrt m/Real.rpow z (1/(2*(d:ℝ))))*Real.sqrt l := by
    have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sz hB)
      (Real.rpow_nonneg (by linarith : 0≤z) (1/(2*(d:ℝ))))
    change B*Real.sqrt S.card/z^(1/(2*(d:ℝ)))≤2*(B*Real.sqrt m/z^(1/(2*(d:ℝ))))*Real.sqrt l
    convert h using 1 <;> ring
  exact (restricted_biased_mass oracle hz P S sq l (by omega) q hq).trans
    (weighted_event_mono (iid p) (iid_nonneg_here p hp hp1) _ _ (by
      intro w hw i
      rw [he]
      exact (hw (root i) (hroot i)).trans rad))

end
end Vale.CompanionSmall
