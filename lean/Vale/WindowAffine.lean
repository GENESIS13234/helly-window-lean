import Vale.WindowTargets
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Basic

/-! A full affine-hull reduction, including preservation of the *least* Helly
number. There is no assumption that E spans its original ambient space. -/
namespace Vale.WindowAffine
open Finset
open scoped Classical
noncomputable section

private abbrev Cert {V : Type*} [AddCommGroup V] [Module ℝ V] (E : Set V) (k : ℕ) :=
  ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
    (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
    ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F

private theorem pullCert {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (E : Set V) (G : Set W) (map : Set V → Set W)
    (cv : ∀ A,Convex ℝ A → Convex ℝ (map A))
    (feasible : ∀ S : Finset (Set V), (∃ x ∈ E, ∀ F ∈ S,x∈F) ↔
      ∃ x ∈ G, ∀ F ∈ S.image map,x∈F)
    {k : ℕ} (h : Cert G k) : Cert E k := by
  classical
  intro S hc no
  obtain ⟨T,ts,sz,nt⟩ := h (S.image map)
    (fun A ha => by obtain ⟨B,hB,rfl⟩ := mem_image.mp ha; exact cv B (hc B hB))
    (fun hh => no ((feasible S).mpr hh))
  have pick (a : ↥T) : ∃ B ∈ S,map B=a.val := mem_image.mp (ts a.property)
  let f (a : ↥T) := (pick a).choose
  let R := univ.image f
  have mapped : R.image map = T := by
    ext A
    constructor
    · intro hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      obtain ⟨a,_,rfl⟩ := mem_image.mp hB
      exact (pick a).choose_spec.2.symm ▸ a.property
    · intro hA
      let a : ↥T := ⟨A,hA⟩
      exact mem_image.mpr ⟨f a,mem_image_of_mem f (mem_univ _),(pick a).choose_spec.2⟩
  refine ⟨R,?_,?_,fun hh => nt (mapped ▸ (feasible R).mp hh)⟩
  · intro A hA
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    exact (pick a).choose_spec.1
  · calc
      R.card ≤ Fintype.card ↥T := by simpa [R] using (card_image_le (s:=univ) (f:=f))
      _ ≤ k := by simpa using sz

theorem helly_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : W →ᵃ[ℝ] V) (inj : Function.Injective f)
    (G : Set W) (E : Set V) (img : f '' G = E) (h : ℕ) :
    RestrictedHelly G h ↔ RestrictedHelly E h := by
  classical
  have eq (k : ℕ) : Cert G k ↔ Cert E k := by
    constructor
    · apply pullCert E G (fun A => f ⁻¹' A) (fun A hh => hh.affine_preimage f)
      intro S
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨y,hy,rfl⟩ := img.symm ▸ hx
        refine ⟨y,hy,?_⟩
        intro B hB
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        exact h A hA
      · rintro ⟨x,hx,h⟩
        exact ⟨f x,img ▸ Set.mem_image_of_mem f hx,fun A hA => h _ (mem_image_of_mem _ hA)⟩
    · apply pullCert G E (fun A => f '' A) (fun A hh => hh.affine_image f)
      intro S
      constructor
      · rintro ⟨x,hx,h⟩
        refine ⟨f x,img ▸ Set.mem_image_of_mem f hx,?_⟩
        intro B hB
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        exact Set.mem_image_of_mem f (h A hA)
      · rintro ⟨x,hx,h⟩
        obtain ⟨y,hy,rfl⟩ := img.symm ▸ hx
        exact ⟨y,hy,fun A hA => inj.mem_set_image.mp (h _ (mem_image_of_mem _ hA))⟩
  change IsLeast {k | Cert G k} h ↔ IsLeast {k | Cert E k} h
  rw [show {k | Cert G k} = {k | Cert E k} from Set.ext eq]

/-- Full-dimensional E contains an affine basis. Its coordinate zero
hyperplanes are an infeasible family; omitting any one restores a basis
point in E. Thus the Helly number is at least dimension+1. -/
theorem finrank_lt {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Set V) {h : ℕ} (helly : RestrictedHelly E h) (span : affineSpan ℝ E = ⊤) :
    Module.finrank ℝ V < h := by
  classical
  obtain ⟨s,sub,B,hB⟩ := AffineBasis.exists_affine_subbasis span
  let : Finite s := B.finite
  let : Fintype s := Fintype.ofFinite s
  have contains (i : s) : B i ∈ E := by rw [show B i=i.val from congrFun hB i]; exact sub i.property
  let F (i : s) : Set V := (B.coord i) ⁻¹' {0}
  let S := univ.image F
  have nezero (i:s) : B i ∉ F i := by simp [F,B.coord_apply_eq]
  have zero (i j:s) (ne : i≠j) : B j ∈ F i := B.coord_apply_ne ne
  have inj : Function.Injective F := by
    intro i j eq
    by_contra ne
    exact nezero j (eq ▸ zero i j ne)
  obtain ⟨T,ts,small,no⟩ := helly.1 S
    (fun A hA => by obtain ⟨i,_,rfl⟩ := mem_image.mp hA; exact (convex_singleton (0:ℝ)).affine_preimage _)
    (by
      rintro ⟨x,_,hx⟩
      have allz (i:s) : B.coord i x=0 := hx _ (mem_image_of_mem F (mem_univ i))
      have sum := B.sum_coord_apply_eq_one x
      simp only [allz,sum_const_zero,zero_ne_one] at sum)
  have allset : S ⊆ T := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    by_contra missing
    apply no
    refine ⟨B i,contains i,?_⟩
    intro X hX
    obtain ⟨j,_,rfl⟩ := mem_image.mp (ts hX)
    exact zero j i (fun eq => missing (eq ▸ hX))
  have card := (card_le_card allset).trans small
  rw [show S.card = Fintype.card s by simp only [S,card_image_of_injective _ inj,card_univ],
      B.card_eq_finrank_add_one] at card
  omega

/-- Translate the affine span to its direction vector space. We get a real
affine parametrisation, the very same Helly number, and the genuine dimension
bound. -/
theorem intrinsicModel {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Set V) (hne : E.Nonempty) {h : ℕ} (helly : RestrictedHelly E h) :
    let W := (affineSpan ℝ E).direction
    ∃ (f : W →ᵃ[ℝ] V) (G : Set W),Function.Injective f ∧ f '' G=E ∧ G.Nonempty ∧
      RestrictedHelly G h ∧ Module.finrank ℝ W < h := by
  classical
  let S := affineSpan ℝ E
  obtain ⟨x,hx⟩ := hne
  let x₀ : S := ⟨x,subset_affineSpan ℝ E hx⟩
  let : Nonempty S := ⟨x₀⟩
  let e : S.direction ≃ᵃ[ℝ] S := AffineEquiv.vaddConst ℝ x₀
  let f : S.direction →ᵃ[ℝ] V := S.subtype.comp e.toAffineMap
  let G := f ⁻¹' E
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have img : f '' G=E := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro ha
      let q : S := ⟨a,subset_affineSpan ℝ E ha⟩
      have eq : f (e.symm q)=a := congrArg Subtype.val (e.apply_symm_apply q)
      exact ⟨e.symm q,show f (e.symm q)∈E from eq.symm ▸ ha,eq⟩
  have span : affineSpan ℝ G=⊤ := by
    apply top_unique
    intro y _
    apply (AffineSubspace.mem_map_iff_mem_of_injective inj).mp
    rw [AffineSubspace.map_span,img]
    exact (e y).property
  have hh := (helly_image f inj G E img h).mpr helly
  exact ⟨f,G,inj,img,by simpa only [←img,Set.image_nonempty] using (show E.Nonempty from ⟨x,hx⟩),
    hh,finrank_lt G hh span⟩

/-- Restrict any actual open affine cap along the affine parametrization. -/
theorem cap_preimage {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : W →ᵃ[ℝ] V) (E : Set V) (G : Set W) (map : ∀ x ∈ G,f x∈E)
    (H : V → Prop) (half : IsWindowCap E H) : IsWindowCap G (fun y => H (f y)) := by
  obtain ⟨g,t,w⟩ := half
  refine ⟨g.comp f.linear,t-g (f 0),?_⟩
  intro y hy
  change H (f y) ↔ t-g (f 0)<g (f.linear y)
  rw [w _ (map y hy)]
  have dec : f y = f.linear y + f 0 := congrFun f.decomp y
  rw [dec,map_add]
  change _ ↔ _ < g (f.linear y)
  constructor <;> intro h <;> linarith

/-- Exactly the fixed-instance conclusion of WindowTheorem3Target. -/
abbrev FixedMenu {h N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) (P : Fin N → ↥E) (b : Fin h → ℝ) (ε : ℝ) (C : ℕ) (c : ℝ) : Prop :=
  ∃ (final : Finset (Fin h × Finset (Fin N))) (layer : ℕ → Finset (Fin h × Finset (Fin N))),
    final.card ≤ C ∧ (∀ z ∈ final,b z.1-ε ≤ (z.2.card:ℝ)/N) ∧
    (∀ j:ℕ,(2:ℝ)^j*ε≤1 → (layer j).card ≤ C ∧
      ∀ z ∈ layer j,b z.1+c*(2:ℝ)^j*ε ≤ (z.2.card:ℝ)/N) ∧
    ∀ H : Fin h → V → Prop,(∀ i,IsWindowCap E (H i)) →
      (∀ x ∈ E,∃ i,H i x) →
      (∃ z ∈ final,∀ a ∈ z.2,H z.1 (P a).val) ∨
        ∃ j:ℕ,(2:ℝ)^j*ε≤1 ∧ ∃ z ∈ layer j,∀ a ∈ z.2,H z.1 (P a).val

/-- A proof of the deterministic theorem for low-dimensional ambient spaces
is sufficient for *every* nonempty E of Helly number h. The same constants
and all label identities survive the transport. -/
theorem liftMenus {h N C : ℕ} {c ε : ℝ} {b : Fin h → ℝ}
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Set V) (hne : E.Nonempty) (helly : RestrictedHelly E h) (P : Fin N → ↥E)
    (proof : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      ∀ (G : Set W), G.Nonempty → RestrictedHelly G h → Module.finrank ℝ W < h →
      ∀ P' : Fin N → ↥G, FixedMenu G P' b ε C c) : FixedMenu E P b ε C c := by
  classical
  obtain ⟨f,G,_,img,ne,hh,dim⟩ := intrinsicModel E hne helly
  have pre (a : Fin N) : ∃ y ∈ G,f y=(P a).val :=
    (Set.ext_iff.mp img _).mpr (P a).property
  let Q (a : Fin N) : ↥G := ⟨(pre a).choose,(pre a).choose_spec.1⟩
  have eq (a : Fin N) : f (Q a).val=(P a).val := (pre a).choose_spec.2
  obtain ⟨F,L,fc,fm,lm,hit⟩ := proof _ G ne hh dim Q
  refine ⟨F,L,fc,fm,lm,?_⟩
  intro H cap cov
  have inE (x) (hx : x∈G) : f x∈E := (Set.ext_iff.mp img _).mp (Set.mem_image_of_mem f hx)
  simpa only [eq] using hit (fun i x => H i (f x))
    (fun i => cap_preimage f E G inE (H i) (cap i))
    (fun x hx => cov (f x) (inE x hx))

end
end Vale.WindowAffine
