import Vale.WindowUpper
import Vale.WindowAffine
import Vale.WindowInner

namespace Vale.WindowShort
open Finset WindowUpper

/-- Bounded, fixed heavy tests for unions of at most h caps, including
when the original ambient dimension exceeds h. -/
theorem shortLibraries : WindowUpper.ShortLibraries := by
  classical
  intro h hh
  let g := 1/(2*(h:ℝ)^2)
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have gp : 0<g := by dsimp [g]; positivity
  obtain ⟨C,lib⟩ := WindowInner.halfspaceUnionInnerReal.{0} h h g gp
  refine ⟨C,g,gp,?_⟩
  intro V _ _ _ E ne helly n hn P
  obtain ⟨f,G,_,img,_,_,hd⟩ := WindowAffine.intrinsicModel E ne helly
  have pre (a : Fin n) : ∃ y ∈ G,f y=(P a).val := (Set.ext_iff.mp img _).mpr (P a).property
  let W := (affineSpan ℝ E).direction
  let Q (a : Fin n) : W := (pre a).choose
  have eq (a : Fin n) : f (Q a)=(P a).val := (pre a).choose_spec.2
  let pull (q : Cap V) : Cap W := (q.1.comp f.linear,q.2-q.1 (f 0))
  let trace (r : Cap W) := univ.filter fun a => r.2 < r.1 (Q a)
  have tr (q : Cap V) : trace (pull q)=capTrace P q := by
    ext a
    simp only [trace,mem_filter,mem_univ,true_and,mem_capTrace,pull,LinearMap.comp_apply]
    have fd : f (Q a)=f.linear (Q a)+f 0 := congrFun f.decomp (Q a)
    rw [←eq a,fd,map_add]
    constructor <;> intro hz <;> linarith
  obtain ⟨raw,sz,approx⟩ := lib hd.le Q univ
  let L := raw.filter fun X => 1/(h:ℝ)+g ≤ (X.card:ℝ)/n
  refine ⟨L,(card_filter_le _ _).trans sz,fun X hX => (mem_filter.mp hX).2,?_⟩
  intro U h1 hsize heavy
  let S := U.biUnion (capTrace P)
  have ident : (U.image pull).biUnion trace = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨z,hz,ha⟩ := mem_biUnion.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨q,hq,tr q ▸ ha⟩
    · intro ha
      obtain ⟨q,hq,ha⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨pull q,mem_image_of_mem _ hq,(tr q).symm ▸ ha⟩
  obtain ⟨X,hX,sub,err⟩ := approx (U.image pull) (card_image_le.trans hsize)
  change X ⊆ (U.image pull).biUnion trace at sub
  change (((U.image pull).biUnion trace \ X).card:ℝ) ≤ g*(univ:Finset (Fin n)).card at err
  rw [ident] at sub
  rw [ident,card_univ,Fintype.card_fin] at err
  refine ⟨X,mem_filter.mpr ⟨hX,?_⟩,sub⟩
  have card : ((S\X).card:ℝ)+X.card=S.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  have big : (n:ℝ) ≤ ((h:ℝ)-1)*S.card := by
    have hm : (n:ℝ) ≤ ((h-1:ℕ):ℝ)*(S.card:ℝ) := by exact_mod_cast heavy
    rwa [Nat.cast_sub (by omega : 1≤h),Nat.cast_one] at hm
  have hpos : 0<(h:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast h1)
  have y : 1/(h:ℝ) + 2*g ≤ 1/((h:ℝ)-1) := by
    dsimp [g]
    field_simp [ne_of_gt hp,ne_of_gt hpos]
    nlinarith
  have sn : (n:ℝ)/((h:ℝ)-1) ≤ S.card := (div_le_iff₀ hpos).mpr (by linarith only [big])
  have yn := mul_le_mul_of_nonneg_right y (Nat.cast_nonneg n)
  have yn' : (1/(h:ℝ)+2*g)*n ≤ (n:ℝ)/((h:ℝ)-1) := by
    simpa only [one_div,div_eq_mul_inv, one_mul,mul_comm ((h:ℝ)-1)⁻¹] using yn
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
  linarith only [yn'.trans sn,card,err]

end Vale.WindowShort
