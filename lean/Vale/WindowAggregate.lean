import Vale.WindowInitial
import Vale.WindowForest
import Vale.WindowTargets

namespace Vale.WindowAggregate
open Finset
noncomputable section

/-- Uniform, one-sided approximation on arbitrary subsets of labels.
The cost parameter is inverse relative error. -/
def UniformInner (d : ℕ) : Prop := by
  classical
  exact ∀ q : ℝ, 0 < q → ∃ J : ℕ, 1 ≤ J ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V ≤ d →
    ∀ (E : Set V) (N : ℕ) (P : Fin N → ↥E) (U : Finset (Fin N)), U.Nonempty →
    ∃ lib : Finset (Finset (Fin N)), lib.card ≤ J ∧
      ∀ A : V → Prop, IsWindowCap E A →
        let T := U.filter (fun l => A (P l).val)
        ∃ X ∈ lib, X ⊆ T ∧ q * ((T.card : ℝ) - X.card) ≤ U.card

/-- Full deterministic menu construction on the intrinsic ambient space,
with precisely the uniform inner approximation as the remaining input. -/
theorem boundedTests (d : ℕ) (approximate : UniformInner d) :
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        Module.finrank ℝ V ≤ d →
      ∀ (E : Set V), E.Nonempty → RestrictedHelly E (d+1) →
      ∀ (N : ℕ), 0 < N →
      ∀ (P : Fin N → ↥E) (b : Fin (d+1) → ℝ) (ε : ℝ),
        (∑ i, b i = 1) → (∀ i, 1/(2*((d+1:ℕ) : ℝ)) ≤ b i) →
        0 < ε → ε < 1 →
        ∃ (final : Finset (Fin (d+1) × Finset (Fin N)))
          (layer : ℕ → Finset (Fin (d+1) × Finset (Fin N))),
          final.card ≤ C ∧
          (∀ z ∈ final, b z.1 - ε ≤ (z.2.card : ℝ)/N) ∧
          (∀ j : ℕ, (2:ℝ)^j*ε ≤ 1 → (layer j).card ≤ C ∧
            ∀ z ∈ layer j, b z.1 + c*(2:ℝ)^j*ε ≤ (z.2.card : ℝ)/N) ∧
          ∀ H : Fin (d+1) → V → Prop, (∀ i, IsWindowCap E (H i)) →
            (∀ x ∈ E, ∃ i, H i x) →
            (∃ z ∈ final, ∀ a ∈ z.2, H z.1 (P a).val) ∨
            ∃ j : ℕ, (2:ℝ)^j*ε ≤ 1 ∧
              ∃ z ∈ layer j, ∀ a ∈ z.2, H z.1 (P a).val := by
  classical
  let cfg := WindowForest.params d
  let δ : ℝ := 1/(16*((d:ℝ)+1)*((d:ℝ)+3)^2)
  have δpos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J, Jpos, hJ⟩ := approximate (2*((d:ℝ)+1)*cfg.Q)
    (by have := cfg.qpos; positivity)
  obtain ⟨K, Kpos, hK⟩ := approximate (2/δ) (by positivity)
  let Bnd := WindowForest.bound d cfg J
  let C := (d+1)*K + K^(d+1)*Bnd
  let c := min (δ/2) (1/cfg.Q/2)
  have cpos : 0 < c := lt_min (by positivity) (by have := cfg.qpos; positivity)
  refine ⟨C,c,cpos,?_⟩
  intro V _ _ _ hd E hne helly N hN P b ε total lower ep ep1
  have Npos : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let β (i : Fin (d+1)) := b i * (N:ℝ)
  let γ := δ * N
  have γpos : 0 < γ := mul_pos δpos Npos
  have βtotal : ∑ i, β i = (N:ℝ) := by
    simp only [β,← sum_mul,total,one_mul]
  have βlow (i) : (N:ℝ)/(2*((d:ℝ)+1)) ≤ β i := by
    have hi := mul_le_mul_of_nonneg_right (lower i) Npos.le
    simpa only [Nat.cast_add,Nat.cast_one, β,div_mul_eq_mul_div,one_mul] using hi
  have βnon (i) : 0 ≤ β i := (by positivity : 0 ≤ (N:ℝ)/(2*((d:ℝ)+1))) |>.trans (βlow i)
  have βupper (i) : β i ≤ (N:ℝ) := by
    rw [← βtotal]
    exact single_le_sum (fun j _ => βnon j) (mem_univ i)
  have tiny : ((d:ℝ)+1+2)^2*γ < (N:ℝ)/(4*((d:ℝ)+1)) := by
    dsimp [γ,δ]
    have hd0 : (0:ℝ) < (d:ℝ)+1 := by positivity
    have hd1 : (0:ℝ) < (d:ℝ)+3 := by positivity
    field_simp
    nlinarith only [mul_pos Npos (sq_pos_of_pos hd1)]
  have margin := extractionMargin β γ γpos.le βlow tiny
  obtain ⟨M,H,T,aff,cov,tr,rep⟩ := WindowInitial.finiteRepresentatives E P
  obtain ⟨lib,hlib,libGood⟩ := hK V hd E N P univ ⟨⟨0,hN⟩,mem_univ _⟩
  have initialApprox (a i) : ∃ X ∈ lib, X ⊆ T a i ∧
      ((T a i).card : ℝ) - X.card ≤ γ/2 := by
    obtain ⟨X,hX,sub,loss⟩ := libGood (H a i) (aff a i)
    have eq : univ.filter (fun l => H a i (P l).val) = T a i := by
      ext l; simp [tr]
    rw [eq] at sub loss
    refine ⟨X,hX,sub,?_⟩
    rw [card_univ,Fintype.card_fin] at loss
    dsimp [γ]
    have x := (div_le_iff₀ δpos).mp (show 2*(((T a i).card:ℝ)-X.card)/δ ≤ N by
      calc _ = _ := by ring
           _ ≤ _ := loss)
    linarith only [x]
  obtain ⟨heavy,groups,rows,hheavy,hgroup,heavyMass,groupSpec,groupHit⟩ :=
    WindowInitial.initialGroups T β γ γpos lib initialApprox
  have family (B : ↥groups) :
    ∃ (final : Finset (WindowForest.Test (d+1) N))
      (menus : ℕ → Finset (WindowForest.Test (d+1) N)),
       final.card ≤ Bnd ∧ (∀ j,(menus j).card ≤ Bnd) ∧
       (∀ z ∈ final, β z.1-ε*N ≤ (z.2.card:ℝ)) ∧
       (∀ j z, z∈menus j → β z.1+(2^j*ε*N)/cfg.Q/2 ≤ (z.2.card:ℝ)) ∧
       ∀ a∈rows B.val, (∃ z∈final, z.2⊆T a z.1) ∨
        ∃ j:ℕ, 2^j*ε≤1 ∧ ∃ z∈menus j, z.2⊆T a z.1 := by
    let e := (Fintype.equivFin (↥(rows B.val))).symm
    let idx (a : Fin (Fintype.card (↥(rows B.val)))) := (e a).val
    have g (a i) := groupSpec B.val B.property (idx a) (e a).property i
    obtain ⟨f,m,fc,mc,fm,mm,hit⟩ :=
      WindowForest.familyTests E (fun a => H (idx a)) (by omega)
        (fun a => aff (idx a)) (fun a => cov (idx a))
        (fun l => (P l).val) (fun l => (P l).property)
        (fun a => T (idx a)) (fun a => tr (idx a))
        β βtotal βupper hN cfg Jpos
        (fun U hU => by
          obtain ⟨L,hL,Lg⟩ := hJ V hd E N P U hU
          refine ⟨L,hL,?_⟩
          intro a i
          obtain ⟨X,hX,hsub,hx⟩ := Lg (H (idx a) i) (aff (idx a) i)
          have eq : U.filter (fun l => H (idx a) i (P l).val) = T (idx a) i ∩ U := by
            ext l; simp [tr, and_comm]
          rw [eq] at hsub hx
          exact ⟨X,hX,hsub,hx⟩)
        hne helly B.val γ γpos.le margin (fun a i => (g a i).2.1)
        (fun a i => (g a i).1) (fun a i => (g a i).2.2) ε ep ep1
    refine ⟨f,m,fc,mc,fm,mm,?_⟩
    intro a ha
    have hhit := hit (e.symm ⟨a,ha⟩)
    simpa only [WindowForest.Hits,idx,e.apply_symm_apply] using hhit
  let fin (B : ↥groups) := (family B).choose
  let menu (B : ↥groups) := (family B).choose_spec.choose
  have prop (B : ↥groups) := (family B).choose_spec.choose_spec
  let final := (univ : Finset (↥groups)).biUnion fin
  let layer (j : ℕ) := heavy ∪ (univ : Finset (↥groups)).biUnion (fun B => menu B j)
  have groupsBound : Fintype.card (↥groups) ≤ K^(d+1) := by
    rw [Fintype.card_coe]
    exact hgroup.trans (Nat.pow_le_pow_left hlib _)
  have unionBound (F : ↥groups → Finset (WindowForest.Test (d+1) N))
      (hf : ∀ B, (F B).card ≤ Bnd) :
      ((univ : Finset (↥groups)).biUnion F).card ≤ K^(d+1)*Bnd := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _B : ↥groups, Bnd := sum_le_sum (fun B _ => hf B)
      _ = Fintype.card (↥groups)*Bnd := by simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ groupsBound
  refine ⟨final,layer,?_,?_,?_,?_⟩
  · exact (unionBound fin (fun B => (prop B).1)).trans (Nat.le_add_left _ _)
  · intro z hz
    obtain ⟨B,_,hB⟩ := mem_biUnion.mp hz
    apply (le_div_iff₀ Npos).mpr
    simpa only [β,sub_mul] using (prop B).2.2.1 z hB
  · intro j hj
    constructor
    · exact (card_union_le _ _).trans (Nat.add_le_add
        (hheavy.trans (Nat.mul_le_mul_left _ hlib))
        (unionBound (fun B => menu B j) (fun B => (prop B).2.1 j)))
    · intro z hz
      apply (le_div_iff₀ Npos).mpr
      rcases mem_union.mp hz with hh|hm
      · have hcδ : c ≤ δ/2 := min_le_left _ _
        have scale : c*(2:ℝ)^j*ε ≤ δ/2 := by
          calc
            _ = c*((2:ℝ)^j*ε) := by ring
            _ ≤ c*1 := mul_le_mul_of_nonneg_left hj cpos.le
            _ ≤ _ := by simpa using hcδ
        have l := mul_le_mul_of_nonneg_right scale Npos.le
        have hm := heavyMass z hh
        dsimp [β,γ] at hm
        linarith only [hm,l,show δ*(N:ℝ)/2=δ/2*N by ring,show
          (b z.1+c*2^j*ε)*N=b z.1*N+(c*2^j*ε)*N by ring]
      · obtain ⟨B,_,hB⟩ := mem_biUnion.mp hm
        have hcQ : c ≤ 1/cfg.Q/2 := min_le_right _ _
        have lc := mul_le_mul_of_nonneg_right hcQ (show 0 ≤ (2:ℝ)^j*ε*N by positivity)
        have hm := (prop B).2.2.2.1 j z hB
        dsimp [β] at hm
        have alg : (1/cfg.Q/2)*(2^j*ε*N)=(2^j*ε*N)/cfg.Q/2 := by ring
        have alg' : c*(2^j*ε*N)=(c*2^j*ε)*N := by ring
        rw [alg,alg'] at lc
        linarith only [lc,hm,show (b z.1+c*2^j*ε)*N=b z.1*N+(c*2^j*ε)*N by ring]
  · intro G hG cv
    obtain ⟨a,ha⟩ := rep G hG cv
    rcases groupHit a with ⟨z,hz,sub⟩|⟨B,hB,hr⟩
    · exact .inr ⟨0,by simpa using ep1.le,z,mem_union_left _ hz,fun l hl => (ha _ _).mp (sub hl)⟩
    · let B' : ↥groups := ⟨B,hB⟩
      rcases (prop B').2.2.2.2 a hr with ⟨z,hz,sub⟩|⟨j,hj,z,hz,sub⟩
      · exact .inl ⟨z,mem_biUnion.mpr ⟨B',mem_univ _,hz⟩,fun l hl => (ha _ _).mp (sub hl)⟩
      · exact .inr ⟨j,hj,z,mem_union_right _ (mem_biUnion.mpr ⟨B',mem_univ _,hz⟩),
          fun l hl => (ha _ _).mp (sub hl)⟩

end
end Vale.WindowAggregate
