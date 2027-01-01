import Packing
import Vale.NonShatter
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every strict affine halfspace trace on the supplied labelled points. -/
def halfspaceFamily {N : ℕ} (P : Fin N → V) : Finset (Finset (Fin N)) :=
    univ.filter (fun A => ∃ (f : Module.Dual ℝ V) (b : ℝ), ∀ j, j ∈ A ↔ b < f (P j))

omit [FiniteDimensional ℝ V] in
theorem mem_halfspaceFamily {N : ℕ} (P : Fin N → V) (A : Finset (Fin N)) :
    A ∈ halfspaceFamily P ↔ ∃ (f : Module.Dual ℝ V) (b : ℝ), ∀ j, j ∈ A ↔ b < f (P j) := by
  simp [halfspaceFamily]

theorem halfspace_vcDim {N : ℕ} (P : Fin N → V) :
    (halfspaceFamily P).vcDim ≤ Module.finrank ℝ V + 1 := by
  classical
  apply Finset.sup_le
  intro S hS
  have sh := Finset.mem_shatterer.mp hS
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥S = S.card)).symm
  let lift (i : Fin S.card) : V × ℝ := (P (e i).val,1)
  let g (i : Fin S.card) : Module.Dual ℝ (Module.Dual ℝ (V × ℝ)) :=
    Module.Dual.eval ℝ (V × ℝ) (lift i)
  have realization (p : Fin S.card → Prop) :
      ∃ x : Module.Dual ℝ (V × ℝ), ∀ i, (0:ℝ) < g i x ↔ p i := by
    let T : Finset (Fin N) := S.filter (fun j => ∃ i : Fin S.card, (e i).val = j ∧ p i)
    have Tsub : T ⊆ S := filter_subset _ _
    obtain ⟨A,hA,hinter⟩ := sh Tsub
    obtain ⟨f,b,hf⟩ := (mem_halfspaceFamily P A).mp hA
    let x : Module.Dual ℝ (V × ℝ) :=
      f.comp (LinearMap.fst ℝ V ℝ) - b • (LinearMap.snd ℝ V ℝ)
    refine ⟨x,?_⟩
    intro i
    have q : (e i).val ∈ T ↔ p i := by
      constructor
      · intro ht
        obtain ⟨j,hj,hpj⟩ := (mem_filter.mp ht).2
        have hji : j = i := e.injective (Subtype.ext hj)
        simpa [hji] using hpj
      · intro hp
        exact mem_filter.mpr ⟨(e i).property,⟨i,rfl,hp⟩⟩
    have h : (e i).val ∈ A ↔ p i := by
      rw [←q, ←hinter, mem_inter]
      simp [(e i).property]
    change (0:ℝ) < x (lift i) ↔ p i
    have eval : x (lift i) = f (P (e i).val)-b := by simp [x,lift]
    rw [eval, sub_pos, ←hf, h]
  have hi := Vale.normalsIndependent g (fun _ => 0) realization
  simpa only [Fintype.card_fin, Subspace.dual_finrank_eq, Module.finrank_prod,
    Module.finrank_self] using hi.fintype_card_le_finrank

/-- A fully uniform crude Sauer bound, including empty label sets. -/
theorem vc_polynomial_card {N v : ℕ} (F : Finset (Finset (Fin N)))
    (hv : F.vcDim ≤ v) : F.card ≤ (v+1)*(N+1)^v := by
  classical
  calc
    _ ≤ F.shatterer.card := card_le_card_shatterer _
    _ ≤ ∑ k ∈ Iic F.vcDim, N.choose k := by
      simpa only [Fintype.card_fin] using (card_shatterer_le_sum_vcDim (𝒜:=F))
    _ ≤ ∑ k ∈ Iic v, N.choose k :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => mem_Iic.mpr ((mem_Iic.mp hx).trans hv))
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ _k ∈ Iic v, (N+1)^v := by
      apply sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow N k).trans ((Nat.pow_le_pow_left (by omega) k).trans
        (Nat.pow_le_pow_right (by omega) (mem_Iic.mp hk)))
    _ = _ := by simp [Nat.card_Iic]

theorem halfspace_card {N : ℕ} (P : Fin N → V) :
    (halfspaceFamily P).card ≤
      (Module.finrank ℝ V+2)*(N+1)^(Module.finrank ℝ V+1) :=
  vc_polynomial_card _ (halfspace_vcDim P)

theorem halfspace_pull {N L : ℕ} (P : Fin N → V) (s : Fin L → Fin N) :
    (halfspaceFamily P).image (pull s) ⊆ halfspaceFamily (P ∘ s) := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
  obtain ⟨f,b,hf⟩ := (mem_halfspaceFamily P A).mp hA
  apply (mem_halfspaceFamily (P ∘ s) _).mpr
  exact ⟨f,b,fun j => by simp [pull,hf]⟩

theorem halfspace_growth {N : ℕ} (P : Fin N → V) :
    PolynomialGrowth (halfspaceFamily P) (Module.finrank ℝ V+2) (Module.finrank ℝ V+1) := by
  intro L s
  have h := (card_le_card (halfspace_pull P s)).trans (halfspace_card (P ∘ s))
  exact_mod_cast h

theorem empty_halfspace {N : ℕ} (P : Fin N → V) : ∅ ∈ halfspaceFamily P := by
  apply (mem_halfspaceFamily P ∅).mpr
  exact ⟨0,0,by simp⟩

theorem full_halfspace {N : ℕ} (P : Fin N → V) : univ ∈ halfspaceFamily P := by
  apply (mem_halfspaceFamily P univ).mpr
  exact ⟨0,-1,by simp⟩

/-- All unions of h halfspace traces (the empty trace allows padding). -/
def unionFamily {N : ℕ} (P : Fin N → V) (h : ℕ) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin h → ↥(halfspaceFamily P))).image
    (fun f => univ.biUnion (fun i => (f i).val))

omit [FiniteDimensional ℝ V] in
theorem mem_unionFamily {N h : ℕ} (P : Fin N → V) (A : Finset (Fin N)) :
    A ∈ unionFamily P h ↔ ∃ f : Fin h → Finset (Fin N), (∀ i, f i ∈ halfspaceFamily P) ∧
      univ.biUnion f = A := by
  constructor
  · intro hm
    obtain ⟨f,_,rfl⟩ := mem_image.mp hm
    exact ⟨fun i => (f i).val,fun i => (f i).property,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact mem_image.mpr ⟨fun i => ⟨f i,hf i⟩,mem_univ _,rfl⟩

theorem union_card {N : ℕ} (P : Fin N → V) (h : ℕ) :
    (unionFamily P h).card ≤
      (Module.finrank ℝ V+2)^h*(N+1)^((Module.finrank ℝ V+1)*h) := by
  have h1 : (unionFamily P h).card ≤ (halfspaceFamily P).card^h := by
    unfold unionFamily
    simpa only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
      (card_image_le (s := (univ : Finset (Fin h → ↥(halfspaceFamily P))))
        (f := fun f => univ.biUnion (fun i => (f i).val)))
  exact h1.trans (by
    rw [pow_mul, ←mul_pow]
    exact Nat.pow_le_pow_left (halfspace_card P) _)

theorem union_pull {N L : ℕ} (P : Fin N → V) (h : ℕ) (s : Fin L → Fin N) :
    (unionFamily P h).image (pull s) ⊆ unionFamily (P ∘ s) h := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
  obtain ⟨f,hf,rfl⟩ := (mem_unionFamily P A).mp hA
  apply (mem_unionFamily (P ∘ s) _).mpr
  refine ⟨fun i => pull s (f i),fun i => halfspace_pull P s
    (mem_image.mpr ⟨f i,hf i,rfl⟩),?_⟩
  ext j
  simp [pull]

theorem union_growth {N : ℕ} (P : Fin N → V) (h : ℕ) :
    PolynomialGrowth (unionFamily P h) (((Module.finrank ℝ V+2:ℕ):ℝ)^h)
      ((Module.finrank ℝ V+1)*h) := by
  intro L s
  have h1 := (card_le_card (union_pull P h s)).trans (union_card (P ∘ s) h)
  exact_mod_cast h1

/-- Explicit actual-trace polynomial net for unions of h affine halfspaces.
No assumptions on repeated sites or their geometry. -/
theorem union_polynomial_net {N : ℕ} (P : Fin N → V) (h : ℕ) (δ : ℝ)
    (hN : 0 < N) (hh : 0 < h) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    let v := (Module.finrank ℝ V+1)*h
    let C : ℝ := ((Module.finrank ℝ V+2:ℕ):ℝ)^h
    ∃ Q : Finset (Finset (Fin N)), Q ⊆ unionFamily P h ∧
      (Q.card : ℝ) ≤ (C*((4*(v:ℝ)+3)/δ)^v)^2 ∧
      ∀ A ∈ unionFamily P h, ∃ B ∈ Q, (separation A B).card ≤ δ*N := by
  dsimp
  exact polynomial_actual_trace_net _ _ _ _ hN (Nat.mul_pos (by omega) hh) (by positivity)
    hd hd1 (union_growth P h)

end
end Vale.CompanionPacking
