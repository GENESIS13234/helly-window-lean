import RandomCellGeometry
import RandomPairMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Vale.CompanionSmall
open Finset
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

private theorem fairAvg_cons' {n:ℕ} (f:(Fin (n+1)→Bool)→ℝ) :
    fairAvg f=(fairAvg (fun w:Fin n→Bool=>f (Fin.cons false w))+
       fairAvg (fun w:Fin n→Bool=>f (Fin.cons true w)))/2 := by
  classical
  unfold fairAvg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,← add_div,pow_succ,div_div]
  rw [add_comm]
  rfl

private theorem fairAvg_const' {n:ℕ} (c:ℝ) : fairAvg (fun _:Fin n→Bool=>c)=c := by
  simp [fairAvg,Fintype.card_fun,nsmul_eq_mul]

private theorem fairAvg_mono' {n:ℕ} {f g:(Fin n→Bool)→ℝ} (h:∀ w,f w≤g w) :
    fairAvg f≤fairAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _=>h w)) (by positivity)

/-- For any finite functions of independent signs supported on pairwise
disjoint subsets of coordinates, expectation of product exactly factors.
No independence assumption on the functions themselves is postulated. -/
theorem fairAvg_prod_disjoint {J:Type*} [Fintype J] {n:ℕ}
    (F:J→(Fin n→Bool)→ℝ) (S:J→Finset (Fin n))
    (hdis:Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hdep:∀ j,∀ u v:Fin n→Bool,(∀ k∈S j,u k=v k)→F j u=F j v) :
    fairAvg (fun w=>∏ j,F j w) = ∏ j,fairAvg (F j) := by
  classical
  induction n with
  | zero =>
    have huniq : ∀ w:Fin 0→Bool,w=(fun i=>Fin.elim0 i) := by
      intro w;funext i;exact Fin.elim0 i
    unfold fairAvg
    simp_rw [huniq]
    simp
  | succ n ih =>
    let T (j:J) := univ.filter (fun k:Fin n=>k.succ∈S j)
    let G (b:Bool) (j:J) (w:Fin n→Bool) := F j (Fin.cons b w)
    have hd : Pairwise (fun i j=>Disjoint (T i) (T j)) := by
      intro i j hne
      rw [disjoint_left]
      intro k hi hj
      exact (disjoint_left.mp (hdis hne) (mem_filter.mp hi).2) (mem_filter.mp hj).2
    have hdp (b:Bool) (j:J) (u v:Fin n→Bool) (h:∀ k∈T j,u k=v k) : G b j u=G b j v := by
      apply hdep
      intro k hk
      revert hk
      refine Fin.cases ?_ (fun k=>?_) k
      · intro _;rfl
      · intro hk
        simp [Fin.cons_succ]
        apply h
        exact mem_filter.mpr ⟨mem_univ _,by simpa using hk⟩
    have hcut (j:J) (h0:0∉S j) : fairAvg (G false j)=fairAvg (G true j) := by
      congr 1
      funext w
      apply hdep
      intro k hk
      revert hk
      refine Fin.cases ?_ (fun k=>?_) k
      · intro hk;exact (h0 hk).elim
      · intro _;rfl
    rw [fairAvg_cons']
    change (fairAvg (fun w=>∏ j,G false j w)+fairAvg (fun w=>∏ j,G true j w))/2=_
    rw [ih (G false) T hd (hdp false),ih (G true) T hd (hdp true)]
    have hall (j:J):fairAvg (F j)=(fairAvg (G false j)+fairAvg (G true j))/2 := fairAvg_cons' _
    simp_rw [hall]
    by_cases h0 : ∃ j,0∈S j
    · obtain ⟨j,hj⟩ := h0
      have he (i:J) (hi:i≠j) : fairAvg (G false i)=fairAvg (G true i) :=
        hcut i (fun h=>(disjoint_left.mp (hdis hi) h) hj)
      rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ _ (mem_univ j),
        ← mul_prod_erase _ _ (mem_univ j)]
      have heq : (∏ i∈univ.erase j,fairAvg (G true i))=
          ∏ i∈univ.erase j,fairAvg (G false i) := by
        apply prod_congr rfl
        intro i hi
        exact (he i (mem_erase.mp hi).1).symm
      rw [heq]
      have heq' : (∏ i∈univ.erase j,(fairAvg (G false i)+fairAvg (G true i))/2)=
          ∏ i∈univ.erase j,fairAvg (G false i) := by
        apply prod_congr rfl
        intro i hi
        rw [← he i (mem_erase.mp hi).1];ring
      rw [heq']
      ring
    · push_neg at h0
      simp_rw [← hcut _ (h0 _)]
      have hep : (∏ j,(fairAvg (G false j)+fairAvg (G false j))/2)=
          ∏ j,fairAvg (G false j) := by
        apply prod_congr rfl;intro j _;ring
      rw [hep]
      ring

/-- Disjoint weighted cell sums concentrate: at least one forty-eighth
of the cells exceed half their individual variance, with exception
probability at most exp(−number_of_cells/48). -/
theorem disjoint_fair_cells_lower {J:Type*} [Fintype J] {n:ℕ}
    (c:J→Fin n→ℝ)
    (hdis:∀ i j,i≠j→∀ k,c i k=0∨c j k=0)
    (hvar:∀ j,0<∑ i,(c j i)^2) :
    ((univ.filter (fun w:Fin n→Bool =>
      ((univ.filter (fun j:J=>(∑ i,(c j i)^2)/2 ≤ (signedSum (c j) w)^2)).card:ℝ)
        ≤ (Fintype.card J:ℝ)/48)).card:ℝ)/(2:ℝ)^n ≤ Real.exp (-(Fintype.card J:ℝ)/48) := by
  classical
  let N := (Fintype.card J:ℝ)
  let Q (j:J) (w:Fin n→Bool) : Prop := (∑ i,(c j i)^2)/2 ≤ (signedSum (c j) w)^2
  let F (j:J) (w:Fin n→Bool) := if Q j w then Real.exp (-1) else 1
  let S (j:J) := univ.filter (fun i:Fin n=>c j i≠0)
  have hS:Pairwise (fun i j=>Disjoint (S i) (S j)) := by
    intro i j hne
    rw [disjoint_left]
    intro k hi hj
    rcases hdis i j hne k with h|h
    · exact (mem_filter.mp hi).2 h
    · exact (mem_filter.mp hj).2 h
  have hd (j:J) (u v:Fin n→Bool) (h:∀ k∈S j,u k=v k) : F j u=F j v := by
    have hh : signedSum (c j) u=signedSum (c j) v := by
      unfold signedSum
      apply sum_congr rfl
      intro i _
      by_cases hz:c j i=0
      · simp [hz]
      · rw [h i (mem_filter.mpr ⟨mem_univ _,hz⟩)]
    simp [F,Q,hh]
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    have h:=Real.add_one_le_exp (1:ℝ)
    linarith
  have hF (j:J): fairAvg (F j)≤Real.exp (-(1:ℝ)/24) := by
    let A := univ.filter (Q j)
    have hp : (1:ℝ)/12≤(A.card:ℝ)/(2:ℝ)^n := weighted_sign_cell_probability (c j) (hvar j)
    have hex : (∑ w:Fin n→Bool,F j w) = A.card*Real.exp (-1)+(Aᶜ.card:ℝ) := by
      rw [← sum_add_sum_compl A]
      have h₁ : (∑ w∈A,F j w)=A.card*Real.exp (-1) := by
        calc
          _ = ∑ _w∈A,Real.exp (-1) := sum_congr rfl (fun w hw=>if_pos ((mem_filter.mp hw).2))
          _ = _ := by simp [nsmul_eq_mul]
      have h₂ : (∑ w∈Aᶜ,F j w)=Aᶜ.card := by
        calc
          _ = ∑ _w∈Aᶜ,(1:ℝ) := sum_congr rfl (fun w hw=>if_neg (fun h=> (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _,h⟩)))
          _ = _ := by simp
      rw [h₁,h₂]
    have hcard : (A.card:ℝ)+(Aᶜ.card:ℝ)=(2:ℝ)^n := by
      exact_mod_cast (by simpa using (card_add_card_compl A))
    unfold fairAvg
    rw [hex]
    have hh : (A.card:ℝ)*Real.exp (-1)+(Aᶜ.card:ℝ) ≤ (23:ℝ)/24*(2:ℝ)^n := by
      have hp' := (le_div_iff₀ (by positivity : 0<(2:ℝ)^n)).mp hp
      have h := mul_le_mul_of_nonneg_left he (show 0≤(A.card:ℝ) by positivity)
      linarith
    exact ((div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr hh).trans
      (by have h:=Real.add_one_le_exp (-(1:ℝ)/24);linarith)
  have hnon (j:J):0≤fairAvg (F j) := by
    unfold fairAvg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro w _
    dsimp [F]
    split <;> positivity
  have hp : fairAvg (fun w=>∏ j,F j w)≤Real.exp (-N/24) := by
    rw [fairAvg_prod_disjoint F S hS hd]
    calc
      _ ≤ ∏ _j:J,Real.exp (-(1:ℝ)/24) :=
        prod_le_prod₀ (fun j _=>hnon j) (fun j _=>hF j)
      _ = _ := by rw [← Real.exp_sum];simp [N,nsmul_eq_mul];ring
  let B := univ.filter (fun w:Fin n→Bool=>((univ.filter (fun j:J=>Q j w)).card:ℝ)≤N/48)
  have hpoint (w:Fin n→Bool): (if w∈B then Real.exp (-N/48) else 0)≤∏ j,F j w := by
    have hg : (∏ j,F j w)=Real.exp (-((univ.filter (fun j:J=>Q j w)).card:ℝ)) := by
      let A := univ.filter (fun j:J=>Q j w)
      rw [← prod_mul_prod_compl A]
      have ha : (∏ j∈A,F j w)=Real.exp (-(A.card:ℝ)) := by
        calc
          _ = ∏ _j∈A,Real.exp (-1) := prod_congr rfl (fun j hj=>if_pos ((mem_filter.mp hj).2))
          _ = _ := by rw [← Real.exp_sum];simp [nsmul_eq_mul]
      have hb : (∏ j∈Aᶜ,F j w)=1 := by
        apply prod_eq_one
        intro j hj
        exact if_neg (fun h=>(mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [ha,hb,mul_one]
    rw [hg]
    by_cases hw:w∈B
    · rw [if_pos hw,Real.exp_le_exp]
      have h := (mem_filter.mp hw).2
      linarith
    · rw [if_neg hw]
      exact (Real.exp_pos _).le
  have h := (fairAvg_mono' hpoint).trans hp
  have heq : fairAvg (fun w=>if w∈B then Real.exp (-N/48) else 0)=
      ((B.card:ℝ)/(2:ℝ)^n)*Real.exp (-N/48) := by
    unfold fairAvg
    rw [← sum_add_sum_compl B]
    have h1 : (∑ w∈B,if w∈B then Real.exp (-N/48) else 0) =
        (B.card:ℝ)*Real.exp (-N/48) := by simp [nsmul_eq_mul]
    have h2 : (∑ w∈Bᶜ,if w∈B then Real.exp (-N/48) else 0)=0 := by
      apply sum_eq_zero
      intro w hw
      exact if_neg (mem_compl.mp hw)
    rw [h1,h2,add_zero]
    ring
  rw [heq] at h
  have h' := (le_div_iff₀ (Real.exp_pos _)).mpr h
  rw [← Real.exp_sub] at h'
  have hex : -N/24-(-N/48)=-N/48 := by ring
  rw [hex] at h'
  exact h'

end
end Vale.CompanionSmall
