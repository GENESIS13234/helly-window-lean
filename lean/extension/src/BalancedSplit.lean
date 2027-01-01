import DyadicRound

namespace Vale.CompanionSmall
open Finset
noncomputable section
open scoped Classical

theorem card_of_indicator {ι : Type*} [Fintype ι] (T : Finset ι)
    (b : ι → ℕ) (hb : ∀ j,b j≤1) :
    ((T.filter (fun j=>b j=1)).card:ℝ) = ∑ j∈T,(b j:ℝ) := by
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro j _
  have h := hb j
  have cases : b j=0 ∨ b j=1 := by omega
  rcases cases with h|h <;> simp [h]

/-- Obtain a split approximating any integral target k/n. First round a
dyadic approximation to the desired fraction on every actual trace. -/
theorem fractional_split {d n k : ℕ} {K:ℝ} (hd : 2≤d) (hK:0≤K)
    (oracle : FullColorOracle d K)
    (np : 0<n) (hk:k≤n)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d))) :
    ∃ A : Finset (Fin n), ∀ g c,
      |((A∩Trace P g c).card:ℝ)-((k:ℝ)/n)*((Trace P g c).card:ℝ)|
        ≤ (K+1)*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
  classical
  let L : ℝ := (2:ℝ)^n
  have Lpos : 0<L := by dsimp [L]; positivity
  let x : ℝ := (k:ℝ)/n
  have x0 : 0≤x := by dsimp [x]; positivity
  have x1 : x≤1 := (div_le_iff₀ (by positivity)).mpr (by simpa using (Nat.cast_le.mpr hk : (k:ℝ)≤n))
  let a : ℕ := ⌊L*x⌋₊
  have al : (a:ℝ)≤L*x := Nat.floor_le (mul_nonneg Lpos.le x0)
  have ah : L*x<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have amax : a≤2^n := by
    have h : (a:ℝ)≤L := al.trans (by nlinarith)
    dsimp [L] at h
    exact_mod_cast h
  obtain ⟨b,hb,bdis⟩ := dyadic_round hd hK oracle P n (fun _=>a) (fun _=>amax)
  let A := univ.filter (fun j => b j=1)
  refine ⟨A,?_⟩
  intro g c
  let T := Trace P g c
  have heq : A∩T=T.filter (fun j=>b j=1) := by ext j; simp [A,and_comm]
  let B : ℝ := (A∩T).card
  let N : ℝ := T.card
  have hB : B = ∑ j∈T,(b j:ℝ) := by dsimp [B]; rw [heq]; exact card_of_indicator T b hb
  have he : |L*B-(a:ℝ)*N| ≤ (L-1)*K*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
    have h := bdis g c
    change |L*(∑ j∈T,(b j:ℝ))-∑ j∈T,(a:ℝ)| ≤ _ at h
    rw [←hB,sum_const,nsmul_eq_mul,mul_comm N (a:ℝ)] at h
    exact h
  have hN0 : 0≤N := by dsimp [N]; positivity
  have hN : N≤L := by
    have hT : T.card≤n := by simpa using T.card_le_univ
    have hpow : (n:ℝ)≤L := by
      dsimp [L]
      exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    exact (Nat.cast_le.mpr hT).trans hpow
  have hp : 1≤Real.rpow (n:ℝ) (Vale.Companion.alpha d) :=
    Real.one_le_rpow (by exact_mod_cast np) (alpha_positive d hd).le
  let S := Real.rpow (n:ℝ) (Vale.Companion.alpha d)
  have H : |L*(B-x*N)| ≤ L*((K+1)*S) := by
    rw [show L*(B-x*N)=(L*B-(a:ℝ)*N)+((a:ℝ)-L*x)*N by ring]
    calc
      _ ≤ |L*B-(a:ℝ)*N|+|((a:ℝ)-L*x)*N| := abs_add_le _ _
      _ ≤ (L-1)*K*S+N := by
        apply add_le_add he
        rw [abs_mul,abs_of_nonneg hN0,abs_of_nonpos (by linarith : (a:ℝ)-L*x≤0)]
        exact (mul_le_mul_of_nonneg_right (show -((a:ℝ)-L*x)≤1 by linarith) hN0).trans (by ring_nf; rfl)
      _ ≤ L*((K+1)*S) := by
        have h1 := mul_le_mul_of_nonneg_right (show L-1≤L by linarith) (show 0≤K*S by positivity)
        have h2 := mul_le_mul_of_nonneg_left hp Lpos.le
        change L*1≤L*S at h2
        nlinarith only [h1,h2,hN]
  rw [abs_mul,abs_of_nonneg Lpos.le] at H
  exact le_of_mul_le_mul_left H Lpos

/-- Nested-set adjustment costs at most the number of changed labels in
any trace. -/
theorem nested_card_change {ι : Type*} [DecidableEq ι] (A B T:Finset ι) (sub:A⊆B) :
    |((B∩T).card:ℝ)-((A∩T).card:ℝ)|≤(B.card:ℝ)-A.card := by
  have hi : A∩T⊆B∩T := fun j hj=>mem_inter.mpr ⟨sub (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩
  have hdiff : (B∩T)\(A∩T)⊆B\A := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨(mem_inter.mp h1).1,fun ha=>h2 (mem_inter.mpr ⟨ha,(mem_inter.mp h1).2⟩)⟩
  have e1 := card_sdiff_add_card_eq_card hi
  have e2 := card_sdiff_add_card_eq_card sub
  have h1 : (((B∩T)\(A∩T)).card:ℝ)+((A∩T).card:ℝ)=((B∩T).card:ℝ) := by exact_mod_cast e1
  have h2 : ((B\A).card:ℝ)+(A.card:ℝ)=(B.card:ℝ) := by exact_mod_cast e2
  have h3 : (((B∩T)\(A∩T)).card:ℝ)≤((B\A).card:ℝ) := by exact_mod_cast card_le_card hdiff
  rw [abs_of_nonneg (by exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hi)))]
  linarith

/-- Exact split size k and uniform trace discrepancy. -/
theorem balanced_split {d n k : ℕ} {K:ℝ} (hd : 2≤d) (hK:0≤K)
    (oracle : FullColorOracle d K)
    (np : 0<n) (hk:k≤n)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d))) :
    ∃ B : Finset (Fin n), B.card=k ∧ ∀ g c,
      |((B∩Trace P g c).card:ℝ)-((k:ℝ)/n)*((Trace P g c).card:ℝ)|
        ≤ 2*(K+1)*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
  classical
  obtain ⟨A,hA⟩ := fractional_split hd hK oracle np hk P
  have hsize : |(A.card:ℝ)-k|≤(K+1)*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
    have h := hA (0 : Module.Dual ℝ (Vale.Companion.Point d)) 0
    simp [Trace] at h
    rwa [div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0)] at h
  have ex : ∃ B : Finset (Fin n), B.card=k ∧ (A⊆B ∨ B⊆A) := by
    by_cases h : k≤A.card
    · obtain ⟨B,hB,hc⟩ := exists_subset_card_eq h
      exact ⟨B,hc,Or.inr hB⟩
    · obtain ⟨B,hB,_,hc⟩ := exists_subsuperset_card_eq (subset_univ A) (by omega : A.card≤k)
        (by simpa using hk : k≤(univ : Finset (Fin n)).card)
      exact ⟨B,hc,Or.inl hB⟩
  obtain ⟨B,hB,hnest⟩ := ex
  refine ⟨B,hB,?_⟩
  intro g c
  let T := Trace P g c
  have cd : |((B∩T).card:ℝ)-((A∩T).card:ℝ)|≤|(A.card:ℝ)-k| := by
    rcases hnest with H|H
    · have hm : (A.card:ℝ)≤k := by rw [←hB]; exact_mod_cast card_le_card H
      rw [abs_of_nonpos (sub_nonpos.mpr hm),←hB,neg_sub]
      exact nested_card_change A B T H
    · have hm : (k:ℝ)≤A.card := by rw [←hB]; exact_mod_cast card_le_card H
      rw [abs_of_nonneg (sub_nonneg.mpr hm),←hB,abs_sub_comm]
      exact nested_card_change B A T H
  let z := ((k:ℝ)/n)*(T.card:ℝ)
  change |((B∩T).card:ℝ)-z|≤_
  rw [show ((B∩T).card:ℝ)-z=(((B∩T).card:ℝ)-((A∩T).card:ℝ))+(((A∩T).card:ℝ)-z) by ring]
  calc
    _ ≤ |((B∩T).card:ℝ)-((A∩T).card:ℝ)|+|((A∩T).card:ℝ)-z| := abs_add_le _ _
    _ ≤ _ := by
      have h := add_le_add (cd.trans hsize) (hA g c)
      linarith only [h]

end
end Vale.CompanionSmall
