import PartialIncrementCollision
import CompanionTargets
namespace Vale.CompanionSmall
open Finset
noncomputable section

def signValue (b:Bool) : ℝ := if b then 1 else -1
def partialValue {n:ℕ} (u v:Fin n→Bool) (i:Fin n) : ℝ :=
  (signValue (u i)-signValue (v i))/2

theorem partial_value_range {n:ℕ} (u v:Fin n→Bool) (i:Fin n) :
    partialValue u v i = -1 ∨ partialValue u v i=0 ∨ partialValue u v i=1 := by
  cases hu:u i <;> cases hv:v i <;> simp [partialValue,signValue,hu,hv] <;> norm_num

theorem partial_value_nonzero_iff {n:ℕ} (u v:Fin n→Bool) (i:Fin n) :
    partialValue u v i ≠0 ↔ u i≠v i := by
  cases hu:u i <;> cases hv:v i <;> simp [partialValue,signValue,hu,hv] <;> norm_num

theorem partial_value_weighted {n:ℕ} (a:Fin n→ℝ) (u v:Fin n→Bool) :
    ∑ i,a i*partialValue u v i = (signedSum a u-signedSum a v)/2 := by
  unfold partialValue signedSum signValue
  simp_rw [←mul_div_assoc,mul_sub]
  rw [←sum_div,sum_sub_distrib]

/-- If a trace indicator is the sum of its path increments, the collision
bounds add along the path, with the exact half-difference factor. -/
theorem partial_trace_from_path {n:ℕ} {J:Type*} [Fintype J] [DecidableEq J]
    (a:J→Fin n→ℝ) (Δ:J→ℝ) (u v:Fin n→Bool)
    (hc:∀ j, |signedSum (a j) u-signedSum (a j) v|≤Δ j)
    (T:Finset (Fin n)) (path:Finset J)
    (hrepr:∀ i, (if i∈T then (1:ℝ) else 0)=∑ j∈path,a j i) :
    |∑ i∈T,partialValue u v i| ≤ (∑ j∈path,Δ j)/2 := by
  classical
  have eq : (∑ i∈T,partialValue u v i) =
      ∑ i:Fin n,(if i∈T then (1:ℝ) else 0)*partialValue u v i := by
    simp [ite_mul,sum_ite_mem]
  rw [eq]
  simp_rw [hrepr,sum_mul]
  rw [sum_comm]
  simp_rw [partial_value_weighted]
  calc
    _ ≤ ∑ j∈path, |(signedSum (a j) u-signedSum (a j) v)/2| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈path,Δ j/2 := by
      apply sum_le_sum
      intro j _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (hc j) (by norm_num)
    _ = _ := by rw [sum_div]

/-- Generic telescoping path collision implies actual partial coloring
with at most 3n/4 unresolved labels and a trace discrepancy bound. -/
theorem partial_path_coloring {n:ℕ} (hn:20≤n) {J:Type*} [Fintype J] [DecidableEq J]
    (a:J→Fin n→ℝ) (Δ:J→ℝ) (hΔ:∀ j,0<Δ j)
    (p:J→ℤ→ℝ) (cost:J→(Fin n→Bool)→ℝ)
    (hp:∀ j k,0≤p j k) (hcost:∀ j w,0≤cost j w)
    (hr : ∀ j w, Real.exp (-cost j w) ≤ p j (nearestSymbol (Δ j) (signedSum (a j) w)))
    (hnorm : ∀ j, ∑ k∈(univ:Finset (Fin n→Bool)).image (fun w=>nearestSymbol (Δ j) (signedSum (a j) w)), p j k ≤1)
    (hav : ∑ j, fairAvg (cost j) ≤ ((n:ℝ)*Real.log (21/20))/2)
    (F:Finset (Finset (Fin n))) (B:ℝ)
    (paths:∀ T∈F,∃ path:Finset J,(∀ i,(if i∈T then (1:ℝ) else 0)=∑ j∈path,a j i) ∧
      (∑ j∈path,Δ j)/2≤B) :
    ∃ v:Fin n→ℝ, (∀ i,v i= -1 ∨ v i=0 ∨ v i=1) ∧
      4*((univ.filter (fun i=>v i=0)).card)≤3*n ∧
      ∀ T∈F, |∑ i∈T,v i|≤B := by
  classical
  obtain ⟨u,v,hd,hc⟩ := partial_increment_collision hn a Δ hΔ p cost hp hcost hr hnorm hav
  refine ⟨partialValue u v,partial_value_range u v,?_,?_⟩
  · have he : (univ.filter (fun i=>partialValue u v i≠0)).card=signDist u v := by
      unfold signDist
      congr 1
      ext i
      simp [partial_value_nonzero_iff]
    have hsum : (univ.filter (fun i=>partialValue u v i=0)).card + signDist u v=n := by
      rw [←he,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    omega
  · intro T hT
    obtain ⟨path,hr,hw⟩ := paths T hT
    exact (partial_trace_from_path a Δ u v hc T path hr).trans hw

end
end Vale.CompanionSmall
