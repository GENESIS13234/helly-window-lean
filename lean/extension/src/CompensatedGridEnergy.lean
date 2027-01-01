import RadialTentEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import SmallDeterministic
namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def compensatedWeight {I:Type*} [Fintype I] (w:I→ℝ) : Option I → ℝ
  | none => -(∑ i,w i)
  | some i => w i

def compensatedPosition {I:Type*} (x:I→E) (z:E) : Option I → E
  | none => z
  | some i => x i

theorem compensated_total {I:Type*} [Fintype I] (w:I→ℝ) :
    ∑ i, compensatedWeight w i = 0 := by
  classical
  simp [Fintype.sum_option,compensatedWeight]

theorem compensated_halfspace {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) (z θ:E)
    (t L:ℝ) (hL:0≤L) (hW:|∑ i,w i|≤L)
    (hcap:|projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t|≤L) :
    |projectedCumulative (compensatedWeight w) (fun i=>⟪θ,compensatedPosition x z i⟫_ℝ) t| ≤ 2*L := by
  classical
  unfold projectedCumulative
  rw [Fintype.sum_option]
  change |-(∑ i,w i)*thresholdStep ⟪θ,z⟫_ℝ t + projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t| ≤ _
  by_cases h : ⟪θ,z⟫_ℝ ≤ t
  · rw [thresholdStep,if_pos h,mul_one]
    have hh := abs_add_le (-(∑ i,w i)) (projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t)
    rw [abs_neg] at hh
    linarith
  · rw [thresholdStep,if_neg h,mul_zero,zero_add]
    linarith

/-- Compensating outside atom with the same minimum separation as the original
support. The constant includes the exact factor four from the doubled cap. -/
theorem compensated_separated_energy (e:E) (he:‖e‖=1) :
    ∃ C:ℝ,0<C ∧ ∀ {I:Type*} [Fintype I] (w:I→ℝ) (x:I→E) (z:E) (R L δ:ℝ),
      0≤R → 0≤L → 0<δ → |∑ i,w i|≤L → ‖z‖≤R →
      (∀ i, ‖x i‖≤R) → (∀ i,δ≤‖x i-z‖) →
      (∀ i j,i≠j → δ≤‖x j-x i‖) →
      (∀ θ:E, ‖θ‖≤1 → ∀ t:ℝ,
        |projectedCumulative w (fun i=>⟪θ,x i⟫_ℝ) t|≤L) →
      ∑ i,w i^2 ≤ C*R*L^2/δ := by
  obtain ⟨C,hC,hbound⟩ := separated_atoms_halfspace_energy e he
  refine ⟨4*C,by positivity,?_⟩
  intro I _ w x z R L δ hR hL hδ hmass hz hx hdist hsep hcap
  have hnorm (i:Option I) : ‖compensatedPosition x z i‖≤R := by
    cases i with
    | none => exact hz
    | some i => exact hx i
  have hsep' (i j:Option I) (hij:i≠j) : δ≤‖compensatedPosition x z j-compensatedPosition x z i‖ := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hdist j
    | some i =>
      cases j with
      | none => simpa [compensatedPosition,norm_sub_rev z (x i)] using hdist i
      | some j => exact hsep i j (fun h=>hij (congrArg some h))
  have hb := hbound (compensatedWeight w) (compensatedPosition x z) R (2*L) δ hR
    (by positivity) hδ (compensated_total w) hnorm hsep'
    (fun θ hθ t => compensated_halfspace w x z θ t L hL hmass (hcap θ hθ t))
  rw [Fintype.sum_option] at hb
  change (-(∑ i,w i))^2+∑ i,w i^2 ≤ _ at hb
  calc
    _ ≤ (-(∑ i,w i))^2+∑ i,w i^2 := by linarith [sq_nonneg (-(∑ i,w i))]
    _ ≤ _ := hb
    _ = _ := by ring

abbrev Grid (d q:ℕ) := Fin d → Fin q
abbrev ED (d:ℕ) := EuclideanSpace ℝ (Fin d)

def gridPosition {d q:ℕ} (a:Grid d q) : ED d :=
  WithLp.toLp 2 (fun k:Fin d => ((a k).val:ℝ)/q)

def outsideAtom (d:ℕ) : ED d := WithLp.toLp 2 (fun _ : Fin d => (-1:ℝ))

theorem gridPosition_coord_le {d q:ℕ} (hq:0<q) (a:Grid d q) (k:Fin d) :
    0 ≤ gridPosition a k ∧ gridPosition a k ≤ 1 := by
  change 0 ≤ ((a k).val:ℝ)/q ∧ ((a k).val:ℝ)/q≤1
  constructor
  · positivity
  · rw [div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)]
    simp

theorem gridPosition_norm {d q:ℕ} (hq:0<q) (a:Grid d q) :
    ‖gridPosition a‖≤Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (1:ℝ) := by
      apply sum_le_sum
      intro k _
      obtain ⟨h₁,h₂⟩ := gridPosition_coord_le hq a k
      rw [Real.norm_eq_abs,abs_of_nonneg h₁]
      nlinarith
    _ = _ := by simp

theorem outsideAtom_norm (d:ℕ) : ‖outsideAtom d‖=Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  simp [outsideAtom]

theorem gridPosition_sep {d q:ℕ} (hq:0<q) {a b:Grid d q} (hab:a≠b) :
    1/(q:ℝ) ≤ ‖gridPosition b-gridPosition a‖ := by
  have hex : ∃ k, a k≠b k := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨k,hk⟩ := hex
  have hi : |((b k).val:ℝ)-((a k).val:ℝ)|≥1 := by
    have hn : (a k).val ≠ (b k).val := fun h => hk (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h|h
    · have hh : ((a k).val:ℝ)+1≤(b k).val := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith))
    · have hh : ((b k).val:ℝ)+1≤(a k).val := by exact_mod_cast h
      exact le_abs.mpr (Or.inr (by linarith))
  have hnorm := PiLp.norm_apply_le (gridPosition b-gridPosition a) k
  change ‖((b k).val:ℝ)/q-((a k).val:ℝ)/q‖ ≤ _ at hnorm
  rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (by exact_mod_cast hq : (0:ℝ)<q)] at hnorm
  exact (div_le_div_of_nonneg_right hi (by positivity)).trans hnorm

theorem gridPosition_outside_sep {d q:ℕ} (hd:0<d) (hq:0<q) (a:Grid d q) :
    1/(q:ℝ) ≤ ‖gridPosition a-outsideAtom d‖ := by
  let k : Fin d := ⟨0,hd⟩
  have hnorm := PiLp.norm_apply_le (gridPosition a-outsideAtom d) k
  change ‖((a k).val:ℝ)/q-(-1)‖≤_ at hnorm
  have hpos : 0≤((a k).val:ℝ)/q := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hnorm
  have hq1:(1:ℝ)≤q := by exact_mod_cast hq
  have h : 1/(q:ℝ)≤1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<q)]
    simpa using hq1
  linarith

theorem grid_halfspace_energy (d:ℕ) (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ q:ℕ,0<q → ∀ w:Grid d q→ℝ, ∀ L:ℝ,0≤L →
      |∑ i,w i|≤L →
      (∀ θ : ED d, ‖θ‖≤1 → ∀ t:ℝ,
        |projectedCumulative w (fun i=>⟪θ,gridPosition i⟫_ℝ) t|≤L) →
      ∑ i,w i^2 ≤ C*q*L^2 := by
  let k:Fin d := ⟨0,hd⟩
  let e : ED d := WithLp.toLp 2 (fun i:Fin d=>if i=k then (1:ℝ) else 0)
  have he : ‖e‖=1 := by
    classical
    rw [EuclideanSpace.norm_eq]
    simp [e]
  obtain ⟨C,hC,hbound⟩ := compensated_separated_energy e he
  have hR : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  refine ⟨C*Real.sqrt d,by positivity,?_⟩
  intro q hq w L hL hmass hcap
  have h := hbound w gridPosition (outsideAtom d) (Real.sqrt d) L (1/(q:ℝ))
    hR.le hL (by positivity) hmass (outsideAtom_norm d).le (gridPosition_norm hq)
    (gridPosition_outside_sep hd hq) (fun _ _ h=>gridPosition_sep hq h) hcap
  calc
    _ ≤ _ := h
    _ = _ := by rw [one_div,div_inv_eq_mul]; ring
end
end Vale.CompanionSmall
