import FairCellConcentration
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Count all fair sign assignments meeting total/halfspace caps. Under a
deterministically specified good-cell geometry in one modulo-three class,
the probability is exponentially small, with the explicit factor two
from the common scale argument. -/
theorem random_pair_given_good_cells (d:ℕ) (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ {n q:ℕ} (x:Fin n→ED d) (L v:ℝ) (good:Finset (Grid d q)),
      0<q → 0<L → 0<v → (∀ i k,0≤x i k ∧ x i k≤1) →
      (∀ a∈good,∀ b∈good,gridResidue a=gridResidue b) →
      (∀ a∈good,v≤((univ.filter (fun i=>x i∈scaledMiddle (1/(q:ℝ)) a)).card:ℝ)) →
      C*q*L^2 < (good.card:ℝ)*v/96 →
      ((univ.filter (fun w:Fin n→Bool=>
        |∑ i, (if w i then (1:ℝ) else -1)|≤L ∧
        ∀ θ:ED d, ‖θ‖≤1 → ∀ t:ℝ,
          |projectedCumulative (fun i=>if w i then (1:ℝ) else -1)
            (fun i=>inner ℝ θ (x i)) t|≤L)).card:ℝ)/(2:ℝ)^n ≤
      2*Real.exp (-(good.card:ℝ)/48) := by
  obtain ⟨C,hC,henergy⟩ := random_cell_common_energy d hd
  refine ⟨C,hC,?_⟩
  intro n q x L v good hq hL hv hx hres hgood hsmall
  classical
  let w (u:Fin n→Bool) (i:Fin n):ℝ := if u i then 1 else -1
  let G := univ.filter (fun u:Fin n→Bool=>|∑ i,w u i|≤L ∧
    ∀ θ:ED d,‖θ‖≤1 → ∀ t:ℝ,|projectedCumulative (w u) (fun i=>inner ℝ θ (x i)) t|≤L)
  obtain ⟨coeff,hcoeff,hmid,hdis,hcount⟩ := henergy G w x q L hq hL hx
    (fun j hj=>(mem_filter.mp hj).2.1) (fun j hj=>(mem_filter.mp hj).2.2)
  let c (a:good) := coeff a.val
  have hvar (j:good) : v≤∑ i,(c j i)^2 := by
    have h := hgood j.val j.prop
    apply h.trans
    let A := univ.filter (fun i=>x i∈scaledMiddle (1/(q:ℝ)) j.val)
    calc
      _ = ∑ _i∈A,(1:ℝ) := by simp [A]
      _ = ∑ i∈A,(c j i)^2 := by
        apply sum_congr rfl
        intro i hi
        simp [c,hmid j.val i (mem_filter.mp hi).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
  have hd' (a b:good) (hab:a≠b) (i:Fin n) : c a i=0∨c b i=0 :=
      hdis a.val b.val (fun h=>hab (Subtype.ext h)) (hres a.val a.prop b.val b.prop) i
  have hprob := disjoint_fair_cells_lower c hd' (fun j=>hv.trans_le (hvar j))
  let B := univ.filter (fun u:Fin n→Bool=>
      ((univ.filter (fun j:good=>(∑ i,(c j i)^2)/2≤(signedSum (c j) u)^2)).card:ℝ)
          ≤ (Fintype.card good:ℝ)/48)
  let G' := G.filter (fun u=>(∑ a,(∑ i,w u i*coeff a i)^2)≤C*q*L^2)
  have hsub : G'⊆B := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hsmall' := (mem_filter.mp hu).2
    let A := univ.filter (fun j:good=>(∑ i,(c j i)^2)/2≤(signedSum (c j) u)^2)
    have hsum : (A.card:ℝ)*(v/2)≤∑ a,(∑ i,w u i*coeff a i)^2 := by
      calc
        _ = ∑ _j∈A,v/2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j∈A,(signedSum (c j) u)^2 :=
          sum_le_sum (fun j hj=>by linarith [hvar j,(mem_filter.mp hj).2])
        _ ≤ ∑ j:good,(signedSum (c j) u)^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
        _ = ∑ a∈good,(∑ i,w u i*coeff a i)^2 := by
          simp only [signedSum,c,w,mul_comm]
          rw [← sum_attach good]
          rfl
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
    have hN : (Fintype.card good:ℝ)=good.card := by simp
    change (A.card:ℝ)≤(Fintype.card good:ℝ)/48
    rw [hN]
    nlinarith [hsum.trans hsmall']
  have hc : (G'.card:ℝ)≤B.card := by exact_mod_cast card_le_card hsub
  have hN : (Fintype.card good:ℝ)=good.card := by simp
  change (B.card:ℝ)/(2:ℝ)^n≤Real.exp (-(Fintype.card good:ℝ)/48) at hprob
  rw [hN] at hprob
  have hG : (G.card:ℝ)/2≤G'.card := hcount
  have hden : 0<(2:ℝ)^n := by positivity
  have hprob' := (div_le_iff₀ hden).mp hprob
  change (G.card:ℝ)/(2:ℝ)^n≤_
  apply (div_le_iff₀ hden).mpr
  nlinarith [hG,hc,hprob']

end
end Vale.CompanionSmall
