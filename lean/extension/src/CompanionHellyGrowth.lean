import CompanionGroup
import PackingUnionBridge
import Vale.WindowAffine
namespace Vale.CompanionUpper
open Finset Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators

noncomputable def hellyGrowthC (h : ℕ) : ℝ := ((h+1:ℕ):ℝ)^h
def hellyGrowthV (h : ℕ) : ℕ := h*h

theorem hellyGrowthC_nonneg (h : ℕ) : 0≤hellyGrowthC h := by unfold hellyGrowthC; positivity
theorem hellyGrowthV_pos {h : ℕ} (hh : 0<h) : 0<hellyGrowthV h := Nat.mul_pos hh hh

theorem full_mem_unionTraces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n h : ℕ} {E : Set V} (P : Fin n→↥E) (hh : 0<h) :
    univ∈unionTraces P h := by
  classical
  let Q : Cap V := (0,-1)
  have eq : capTrace P Q=univ := by
    ext j; simp [mem_capTrace,Q]
  unfold unionTraces
  exact mem_filter.mpr ⟨mem_univ _,{Q},by simpa using (show 1≤h by omega),by simp [eq]⟩

/-- Restricting every labelled cap union to the intrinsic affine span
keeps exact label identities, hence yields a polynomial trace bound
depending only on the restricted Helly number. The ambient dimension
does not occur in the bound. -/
theorem unionTraces_hellyGrowth {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {n h : ℕ} {E : Set V}
    (P : Fin n→↥E) (ne : E.Nonempty) (helly : Vale.RestrictedHelly E h) :
    PolynomialGrowth (unionTraces P h) (hellyGrowthC h) (hellyGrowthV h) := by
  classical
  obtain ⟨f,G,finj,img,gne,ghelly,dim⟩ := Vale.WindowAffine.intrinsicModel E ne helly
  have pre (j : Fin n) : ∃ y∈G,f y=(P j).val :=
    (Set.ext_iff.mp img _).mpr (P j).property
  let P' (j : Fin n) : ↥G := ⟨(pre j).choose,(pre j).choose_spec.1⟩
  have eq (j : Fin n) : f (P' j).val=(P j).val := (pre j).choose_spec.2
  let lift (q : Cap V) : Cap ((affineSpan ℝ E).direction) :=
    (q.1.comp f.linear,q.2-q.1 (f 0))
  have capEq (q : Cap V) : capTrace P q=capTrace P' (lift q) := by
    ext j
    simp only [mem_capTrace,lift,LinearMap.comp_apply]
    have decomp : q.1 (P j).val=q.1 (f.linear (P' j).val)+q.1 (f 0) := by
      rw [← eq j,show f (P' j).val=f.linear (P' j).val+f 0 from congrFun f.decomp _,map_add]
    rw [decomp]
    constructor <;> intro H <;> linarith
  have sub : unionTraces P h ⊆ unionFamily (fun j => (P' j).val) h := by
    intro A hA
    unfold unionTraces at hA
    obtain ⟨U,hU,rfl⟩ := (mem_filter.mp hA).2
    have eu : (U.image lift).biUnion (capTrace P')=U.biUnion (capTrace P) := by
      ext j
      simp only [mem_biUnion,mem_image]
      constructor
      · rintro ⟨q,⟨p,hp,rfl⟩,hj⟩
        exact ⟨p,hp,capEq p ▸ hj⟩
      · rintro ⟨p,hp,hj⟩
        exact ⟨lift p,⟨p,hp,rfl⟩,capEq p ▸ hj⟩
    rw [← eu]
    exact capUnion_mem_unionFamily P' _ (card_image_le.trans hU)
  have grow := union_growth (fun j => (P' j).val) h
  intro L s
  apply (Nat.cast_le.mpr (card_le_card (image_subset_image sub))).trans
  apply (grow L s).trans
  have cbase : ((Module.finrank ℝ (affineSpan ℝ E).direction+2:ℕ):ℝ)≤((h+1:ℕ):ℝ) := by
    exact_mod_cast (show Module.finrank ℝ (affineSpan ℝ E).direction+2≤h+1 by omega)
  have vle : (Module.finrank ℝ (affineSpan ℝ E).direction+1)*h≤h*h := by
    exact Nat.mul_le_mul_right _ (by omega)
  unfold hellyGrowthC hellyGrowthV
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) cbase _
  · exact pow_le_pow_right₀ (by norm_num) vle
  · positivity
  · positivity
end Vale.CompanionUpper
