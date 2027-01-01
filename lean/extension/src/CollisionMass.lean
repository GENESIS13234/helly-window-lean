import CodeMarkov
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Finite Cauchy-Schwarz from the nonnegative double sum of squared
differences. This avoids requiring a new dependency for Chebyshev. -/
theorem finite_cauchy_sq {I:Type*} (S:Finset I) (f:I→ℝ) :
    (∑ i∈S,f i)^2≤(S.card:ℝ)*(∑ i∈S,(f i)^2) := by
  have h : 0≤∑ i∈S,∑ j∈S,(f i-f j)^2 :=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>sq_nonneg _))
  have he (i) : ∑ j∈S,(f i-f j)^2 =
      (S.card:ℝ)*(f i)^2 - 2*f i*(∑ j∈S,f j) + ∑ j∈S,(f j)^2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  simp_rw [he] at h
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,sum_const,nsmul_eq_mul] at h
  rw [←mul_sum] at h
  nlinarith

/-- Actual pairs of signs with an equal code. -/
def equalCodePairs {n:ℕ} {β:Type*} [DecidableEq β] (F:Finset (Fin n→Bool))
    (code:(Fin n→Bool)→β) : Finset ((Fin n→Bool)×(Fin n→Bool)) :=
  (F×ˢF).filter (fun z=>code z.1=code z.2)

/-- Cardinality equals the sum of squares of exact fibres. -/
theorem equal_code_card {n:ℕ} {β:Type*} [DecidableEq β]
    (F:Finset (Fin n→Bool)) (code:(Fin n→Bool)→β) :
    (equalCodePairs F code).card = ∑ c∈F.image code, (F.filter (fun u=>code u=c)).card^2 := by
  classical
  let B (c:β) := F.filter (fun u=>code u=c)
  have he : equalCodePairs F code=(F.image code).biUnion (fun c=>B c ×ˢ B c) := by
    ext z
    rcases z with ⟨u,v⟩
    simp only [equalCodePairs,mem_filter,mem_product,mem_biUnion,B,mem_image]
    constructor
    · rintro ⟨⟨hu,hv⟩,he⟩
      exact ⟨code u,⟨u,hu,rfl⟩,⟨hu,rfl⟩,⟨hv,he.symm⟩⟩
    · rintro ⟨c,_,⟨hu,he1⟩,⟨hv,he2⟩⟩
      exact ⟨⟨hu,hv⟩,he1.trans he2.symm⟩
  have hd : (↑(F.image code):Set β).PairwiseDisjoint (fun c=>B c×ˢB c) := by
    intro c _ d _ hcd
    apply disjoint_left.mpr
    intro z hc hd
    exact hcd ((mem_filter.mp (mem_product.mp hc).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hd).1).2)
  calc
    _ = ∑ c∈F.image code,(B c×ˢB c).card := by rw [he,card_biUnion hd]
    _ = _ := by simp [B,card_product,pow_two]

/-- Cauchy bound on collision count for a finite code set. -/
theorem equal_code_lower {n:ℕ} {β:Type*} [DecidableEq β]
    (F:Finset (Fin n→Bool)) (code:(Fin n→Bool)→β) :
    (F.card:ℝ)^2≤((F.image code).card:ℝ)*(equalCodePairs F code).card := by
  classical
  have hcard : F.card=∑ c∈F.image code,(F.filter (fun u=>code u=c)).card :=
    card_eq_sum_card_fiberwise (fun a ha=>mem_image_of_mem code ha)
  have hcardR : (F.card:ℝ)=∑ c∈F.image code,((F.filter (fun u=>code u=c)).card:ℝ) := by exact_mod_cast hcard
  have H := finite_cauchy_sq (F.image code) (fun c=>((F.filter (fun u=>code u=c)).card:ℝ))
  have hR : ((equalCodePairs F code).card:ℝ)=
      ∑ c∈F.image code, ((F.filter (fun u=>code u=c)).card:ℝ)^2 := by exact_mod_cast equal_code_card F code
  rwa [←hcardR,←hR] at H

/-- Actual close pairs in a finite family have at most |F|*(9/5)^n
elements, using the proved Hamming ball bound. -/
theorem close_pairs_upper {n:ℕ} (F:Finset (Fin n→Bool)) :
    (((F×ˢF).filter (fun z=>signDist z.1 z.2≤n/4)).card:ℝ)≤(F.card:ℝ)*(9/5:ℝ)^n := by
  classical
  let B (u:Fin n→Bool) := univ.filter (fun v=>signDist v u≤n/4)
  have symm (u v:Fin n→Bool) : signDist u v=signDist v u := by
    unfold signDist
    congr 1
    ext i
    simp [ne_comm]
  have sub : ((F×ˢF).filter (fun z=>signDist z.1 z.2≤n/4)) ⊆
      F.biUnion (fun u=>({u}:Finset (Fin n→Bool))×ˢ B u) := by
    intro z hz
    have h:=mem_filter.mp hz
    refine mem_biUnion.mpr ⟨z.1,(mem_product.mp h.1).1,?_⟩
    refine mem_product.mpr ⟨mem_singleton_self _,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,by simpa [symm] using h.2⟩
  have hb : (((F.biUnion (fun u=>({u}:Finset (Fin n→Bool))×ˢ B u)).card):ℝ)≤
      ∑ u∈F,((B u).card:ℝ) := by
    have h : (F.biUnion (fun u=>({u}:Finset (Fin n→Bool))×ˢ B u)).card≤
        ∑ u∈F,(B u).card := by
      simpa using card_biUnion_le (s:=F) (t:=fun u=>({u}:Finset (Fin n→Bool))×ˢ B u)
    exact_mod_cast h
  calc
    _ ≤ ((F.biUnion (fun u=>({u}:Finset (Fin n→Bool))×ˢ B u)).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ _ := hb
    _ ≤ ∑ u∈F,(9/5:ℝ)^n := sum_le_sum (fun u _=>hamming_ball_card u)
    _ = _ := by simp [nsmul_eq_mul]

/-- Numerical separation of close pairs from the good collision mass. -/
theorem close_mass_gap {n:ℕ} (hn:40≤n) :
    (8:ℝ)*(21/20:ℝ)^n*(2:ℝ)^n*(9/5:ℝ)^n ≤ (2:ℝ)^(2*n) := by
  have hb : (189/200:ℝ)^n≤(189/200:ℝ)^40 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h : (8:ℝ)*(189/200:ℝ)^n≤1 := by
    nlinarith [show (189/200:ℝ)^40≤1/8 from by norm_num]
  have hh := mul_le_mul_of_nonneg_right h (show 0≤(4:ℝ)^n by positivity)
  have he : (21/20:ℝ)^n*(2:ℝ)^n*(9/5:ℝ)^n=(189/200:ℝ)^n*(4:ℝ)^n := by
    rw [←mul_pow,←mul_pow,←mul_pow]
    norm_num
  calc
    _ = 8*((21/20:ℝ)^n*(2:ℝ)^n*(9/5:ℝ)^n) := by ring
    _ = (8*(189/200:ℝ)^n)*(4:ℝ)^n := by rw [he]; ring
    _ ≤ (4:ℝ)^n := by simpa using hh
    _ = _ := by rw [pow_mul]; norm_num

/-- Quantitative distant collision count: variable code budget L, not
merely the central deterministic-case threshold. -/
theorem quantitative_code_collision {n:ℕ} (hn:40≤n)
    {β:Type*} [DecidableEq β] (code:(Fin n→Bool)→β)
    (p:β→ℝ) (cost:(Fin n→Bool)→ℝ)
    (hnon:∀ u,0≤cost u) (hp:∀ b,0≤p b)
    (hc:∀ u,Real.exp (-cost u)≤p (code u))
    (hnorm : ∑ b∈(univ:Finset (Fin n→Bool)).image code,p b≤1)
    (L:ℝ) (hL:0<L) (hLmax : L≤(n:ℝ)*Real.log (21/20))
    (hav : (∑ u:Fin n→Bool,cost u)≤L*(2:ℝ)^n/2) :
    (2:ℝ)^(2*n)*Real.exp (-L)/8 ≤
      (((univ:Finset ((Fin n→Bool)×(Fin n→Bool))).filter
        (fun z=>code z.1=code z.2 ∧ n/4<signDist z.1 z.2)).card:ℝ) := by
  classical
  let G := (univ:Finset (Fin n→Bool)).filter (fun u=>cost u≤L)
  have hg : (2:ℝ)^n/2≤(G.card:ℝ) := many_low_cost_signs cost hnon L hL hav
  have hnormG : ∑ b∈G.image code,p b≤1 :=
    (sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ _)) (fun b _ _=>hp b)).trans hnorm
  have hlow (b:β) (hb:b∈G.image code) : Real.exp (-L)≤p b := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact (Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hu).2)).trans (hc u)
  have hcard := code_card_le_exp (G.image code) p L hnormG hlow
  let Q := equalCodePairs G code
  have hQ := equal_code_lower G code
  change (G.card:ℝ)^2≤((G.image code).card:ℝ)*(Q.card:ℝ) at hQ
  have hC : (2:ℝ)^(2*n)/4≤Real.exp L*(Q.card:ℝ) := by
    have h := sq_le_sq₀ (show 0≤(2:ℝ)^n/2 by positivity) (Nat.cast_nonneg G.card) |>.mpr hg
    have HH := h.trans (hQ.trans (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg Q.card)))
    rw [div_pow,←pow_mul,mul_comm n 2] at HH
    norm_num at HH
    exact HH
  have hclose := close_pairs_upper (univ:Finset (Fin n→Bool))
  have hcl : (((univ:Finset ((Fin n→Bool)×(Fin n→Bool))).filter
      (fun z=>signDist z.1 z.2≤n/4)).card:ℝ) ≤ (2:ℝ)^n*(9/5:ℝ)^n := by
    simpa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hclose
  have hExp : Real.exp L≤(21/20:ℝ)^n := by
    have h := Real.exp_le_exp.mpr hLmax
    rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : 0<(21/20:ℝ))] at h
  have hnum : Real.exp L*((2:ℝ)^n*(9/5:ℝ)^n)≤(2:ℝ)^(2*n)/8 := by
    have h := mul_le_mul_of_nonneg_right hExp (show 0≤(2:ℝ)^n*(9/5:ℝ)^n by positivity)
    have h' := close_mass_gap hn
    linarith
  let D := (univ:Finset ((Fin n→Bool)×(Fin n→Bool))).filter
    (fun z=>code z.1=code z.2 ∧ n/4<signDist z.1 z.2)
  let B := (univ:Finset ((Fin n→Bool)×(Fin n→Bool))).filter
    (fun z=>signDist z.1 z.2≤n/4)
  have hsub : Q⊆D∪B := by
    intro z hz
    have he := (mem_filter.mp hz).2
    by_cases H : n/4<signDist z.1 z.2
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,he,H⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,le_of_not_gt H⟩))
  have hQB : (Q.card:ℝ)≤(D.card:ℝ)+(B.card:ℝ) := by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hE := mul_le_mul_of_nonneg_left hQB (Real.exp_pos L).le
  have hB := mul_le_mul_of_nonneg_left hcl (Real.exp_pos L).le
  have hD : (2:ℝ)^(2*n)/8≤Real.exp L*(D.card:ℝ) := by linarith
  have hh : ((2:ℝ)^(2*n)/8)/Real.exp L≤(D.card:ℝ) :=
    (div_le_iff₀ (Real.exp_pos L)).mpr (by rw [mul_comm (D.card:ℝ) (Real.exp L)]; exact hD)
  rw [div_eq_mul_inv,←Real.exp_neg] at hh
  change (2:ℝ)^(2*n)*Real.exp (-L)/8≤(D.card:ℝ)
  convert hh using 1 <;> ring

end
end Vale.CompanionSmall
