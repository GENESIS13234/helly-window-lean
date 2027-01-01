import RandomPairScale
import RandomPairBounded
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Literal signed-correlation cap from the random-pair lemma, over
all closed affine halfspaces, including the full trace. Every nontrivial
affine halfspace is represented with a unit normal. -/
noncomputable def signedCutCapProbability {d n:ℕ} (x:Fin n→ED d) (L:ℝ) : ℝ :=
  ((univ.filter (fun w:Fin n→Bool=>
      ∀ θ:ED d,‖θ‖≤1 → ∀ t:ℝ,
        |2*projectedCumulative (fun i=>if w i then (1:ℝ) else -1)
          (fun i=>⟪θ,x i⟫_ℝ) t-(∑ i,(if w i then (1:ℝ) else -1))|≤L)).card:ℝ)/(2:ℝ)^n

theorem signedCutCap_le_signCap {d n:ℕ} (x:Fin n→ED d) (L:ℝ) :
    signedCutCapProbability x L≤signCapProbability x L := by
  unfold signedCutCapProbability signCapProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  have h := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have ht := h (0:ED d) (by simp) 0
  have htot : |∑ i,(if w i then (1:ℝ) else -1)|≤L := by
    simp only [inner_zero_left] at ht
    have he : projectedCumulative (fun i=>if w i then (1:ℝ) else -1)
      (fun _ : Fin n => 0) 0 = ∑ i,(if w i then (1:ℝ) else -1) := by
      simp [projectedCumulative,thresholdStep]
    rw [he,show 2*(∑ i,(if w i then (1:ℝ) else -1))-(∑ i,(if w i then (1:ℝ) else -1))=
      (∑ i,(if w i then (1:ℝ) else -1)) by ring] at ht
    exact ht
  refine ⟨htot,?_⟩
  intro θ hθ t
  have hh := h θ hθ t
  rw [abs_le] at htot hh ⊢
  constructor <;> linarith

/-- Companion random-pair lemma, exact finite signed-correlation event
in the actual iid uniform placement measure. The lower cutoff A₁ can
be taken as 1 with suitably small constants c depending on d,D. -/
theorem random_pair_literal :
    ∀ d:ℕ,2≤d → ∀ D:ℝ,0<D →
      ∃ c:ℝ,0<c ∧ ∃ n₀:ℕ,∀ n≥n₀,∀ L:ℝ,
        0<n→0<L→(n:ℝ)^(Vale.Companion.alpha d)≤L→L≤D*Real.sqrt n →
        (Vale.Companion.cubePlacementMeasure d n).real
          {P | Real.exp (-c*((n:ℝ)/L^2)^d)<
            signedCutCapProbability (fun i=>WithLp.toLp 2 (P i)) L}
          ≤ Real.exp (-c*n) := by
  intro d hd D hD
  obtain ⟨c,hc,n₀,h⟩ := random_pair_assemble bounded_sign_cap d hd D hD
  refine ⟨c,hc,n₀,?_⟩
  intro n hn L hn0 hL hlow hu
  have hh := h n hn L hn0 hL hlow hu
  let ν := Vale.Companion.cubePlacementMeasure d n
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d) := cube_placement_product d n
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  apply le_trans _ hh
  apply measureReal_mono _ (measure_ne_top ν _)
  intro P hP
  exact hP.trans_le (signedCutCap_le_signCap (fun i=>WithLp.toLp 2 (P i)) L)

/-- Equivalent ENNReal exception bound convenient for exact measure
union and conditioning steps. -/
theorem random_pair_literal_measure :
    ∀ d:ℕ,2≤d → ∀ D:ℝ,0<D →
      ∃ c:ℝ,0<c ∧ ∃ n₀:ℕ,∀ n≥n₀,∀ L:ℝ,
        0<n→0<L→(n:ℝ)^(Vale.Companion.alpha d)≤L→L≤D*Real.sqrt n →
        Vale.Companion.cubePlacementMeasure d n
          {P | Real.exp (-c*((n:ℝ)/L^2)^d)<
            signedCutCapProbability (fun i=>WithLp.toLp 2 (P i)) L}
          ≤ ENNReal.ofReal (Real.exp (-c*n)) := by
  intro d hd D hD
  obtain ⟨c,hc,n₀,h⟩ := random_pair_literal d hd D hD
  refine ⟨c,hc,n₀,?_⟩
  intro n hn L hn0 hL hlow hu
  let ν := Vale.Companion.cubePlacementMeasure d n
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d) := cube_placement_product d n
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  have hh := ENNReal.ofReal_le_ofReal (h n hn L hn0 hL hlow hu)
  rwa [ofReal_measureReal (by exact measure_ne_top ν _)] at hh
end
end Vale.CompanionSmall
