import CompanionRareAssembly
import PackingUnionBridge

namespace Vale.CompanionLarge
open Finset Vale.WindowUpper Vale.CompanionPacking Vale.CompanionUpper
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

theorem tail_growth_pull {n N v : ℕ} {F : Finset (Finset (Fin n))} {C : ℝ}
    (growth : PolynomialGrowth F C v) (f : Fin N → Fin n) :
    PolynomialGrowth (F.image (pull f)) C v := by
  intro L s
  rw [image_image,show pull s ∘ pull f = pull (f ∘ s) by
    funext H
    ext j
    simp [pull,Function.comp_def]]
  exact growth L (f ∘ s)

/-- Uniform colour words have exactly uniform marginals on any specified
subset of labelled positions, reindexed into an initial segment. -/
theorem restrict_uniform_avg {n l : ℕ} (hl : 0 < l) (S : Finset (Fin n))
    (e : Fin S.card ≃ ↥S) (G : (Fin S.card → Fin l) → ℝ) :
    avg (fun w : Fin n → Fin l => G (fun j => w (e j).val)) = avg G := by
  classical
  let R := {j : Fin n // j ∉ S}
  let f : Fin S.card → Fin n := fun j => (e j).val
  let E : (Fin S.card ⊕ R) ≃ Fin n :=
    (Equiv.sumCongr e (Equiv.refl R)).trans (Equiv.sumCompl (fun j => j∈S))
  let z : ((Fin S.card → Fin l) × (R → Fin l)) ≃ (Fin n → Fin l) :=
    (Equiv.sumArrowEquivProdArrow (Fin S.card) R (Fin l)).symm.trans
      (E.arrowCongr (Equiv.refl (Fin l)))
  have left (u : Fin S.card → Fin l) (v : R → Fin l) :
      (fun j => z (u,v) (e j).val) = u := by
    funext j
    simp [z,E,Equiv.arrowCongr,Equiv.sumCompl_symm_apply_pos (e j)]
  have dim : S.card+Fintype.card R=n := by simpa using Fintype.card_congr E
  unfold avg
  rw [← z.sum_comp (fun w => G (fun j => w (e j).val)),Fintype.sum_prod_type]
  simp only [left,sum_const,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← mul_sum]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have den : (l:ℝ)^n=(l:ℝ)^S.card*(l:ℝ)^(Fintype.card R) :=
    (congrArg (fun j : ℕ => (l:ℝ)^j) dim.symm).trans (pow_add (l:ℝ) _ _)
  rw [den]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)]

/-- Pulling back a trace along the label-set equivalence preserves its
local count and its score. -/
theorem score_restrict_eq {n l : ℕ} (S H : Finset (Fin n))
    (e : Fin S.card ≃ ↥S) (c : Fin l) (w : Fin n → Fin l) (lam : ℝ) :
    score (pull (fun j => (e j).val) H) c (fun j => w (e j).val) lam =
      score (H∩S) c w lam := by
  have count (p : Fin n → Prop) [DecidablePred p] :
      ((pull (fun j => (e j).val) H).filter (fun j => p ((e j).val))).card =
      ((H∩S).filter p).card := by
    let f : Fin S.card → Fin n := fun j => (e j).val
    have fi : Function.Injective f := fun a b eq => e.injective (Subtype.ext eq)
    have im : ((pull f H).filter (fun j => p (f j))).image f = (H∩S).filter p := by
      ext j
      constructor
      · intro hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2,
          (e a).property⟩,(mem_filter.mp ha).2⟩
      · intro hj
        obtain ⟨hHS,hp⟩ := mem_filter.mp hj
        let a := e.symm ⟨j,(mem_inter.mp hHS).2⟩
        have eq : f a = j := by simp [f,a]
        refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,eq⟩
        · rw [eq]; exact (mem_inter.mp hHS).1
        · rw [eq]; exact hp
    rw [← im,card_image_of_injective _ fi]
  have cards : (pull (fun j => (e j).val) H).card = (H∩S).card := by
    simpa using count (fun _ => True)
  have hitsEq : hits (pull (fun j => (e j).val) H) c (fun j => w (e j).val) =
      hits (H∩S) c w := count (fun j => w j=c)
  rw [score,score,cards,hitsEq]

/-- One-colour uniform family tail interface, independent of all placement
sizes. Its uniformity in the family is what permits conditioning on the
actual allocated label subset. -/
def FamilyScoreTail (C : ℝ) (v : ℕ) (m lam u K : ℝ) : Prop :=
  ∀ (N l : ℕ), 2 ≤ l →
    ∀ F : Finset (Finset (Fin N)), univ ∈ F → PolynomialGrowth F C v →
      m/2 ≤ (N:ℝ)/l → (N:ℝ)/l ≤ 2*m →
      ∀ c : Fin l, avg (fun w : Fin N → Fin l =>
        if ∃ H ∈ F,u ≤ score H c w lam then (1:ℝ) else 0) ≤ K

/-- No new tail estimate is assumed for the chosen leaf: the original
uniform-family estimate is applied to its reindexed true restriction. -/
theorem block_tail_from_family {n b r v : ℕ} {F : Finset (Finset (Fin n))}
    {C m lam u K : ℝ} (hb : 2 ≤ b) (full : univ ∈ F) (growth : PolynomialGrowth F C v)
    (tail : FamilyScoreTail C v m lam u K) :
    UniformBlockScoreTail F m lam u K b r := by
  intro l hbl hlu hlr S lo hi c
  let N := S.card
  let e : Fin N ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let f : Fin N → Fin n := fun j => (e j).val
  let F' := F.image (pull f)
  have hl : 2 ≤ l := hb.trans hbl
  have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have full' : univ ∈ F' := by
    refine mem_image.mpr ⟨univ,full,?_⟩
    ext j
    simp [pull]
  have growth' := tail_growth_pull growth f
  have lo' : m/2 ≤ (N:ℝ)/l := (le_div_iff₀ lp).mpr (by nlinarith only [lo])
  have hi' : (N:ℝ)/l ≤ 2*m := (div_le_iff₀ lp).mpr hi
  have H := tail N l hl F' full' growth' lo' hi' c
  have H0 : avg (fun w : Fin n→Fin l => if ∃ H∈F', u≤score H c (fun j => w (e j).val) lam then (1:ℝ) else 0)≤K :=
    (restrict_uniform_avg (show 0<l by omega) S e (fun w => if ∃ H∈F', u≤score H c w lam then (1:ℝ) else 0)).trans_le H
  have eq (w : Fin n → Fin l) :
      (∃ H ∈ F', u ≤ score H c (fun j => w (e j).val) lam) ↔
      (∃ H ∈ F, u ≤ score (H∩S) c w lam) := by
    constructor
    · rintro ⟨H,hH,h⟩
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hH
      exact ⟨X,hX,(score_restrict_eq S X e c w lam) ▸ h⟩
    · rintro ⟨H,hH,h⟩
      exact ⟨pull f H,mem_image.mpr ⟨H,hH,rfl⟩,(score_restrict_eq S H e c w lam).symm ▸ h⟩
  apply le_trans _ H0
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  by_cases h : ∃ X∈F,u≤score (X∩S) c w lam
  · rw [if_pos h,if_pos ((eq w).mpr h)]
  · rw [if_neg h]; split_ifs <;> norm_num

/-- The grouped failure trace family has the polynomial growth of the
padded union family; this applies to every finite ambient module. -/
theorem unionTraces_growth {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {E : Set V} {n h : ℕ} (P : Fin n → ↥E) :
    PolynomialGrowth (unionTraces P h) (((Module.finrank ℝ V+2:ℕ):ℝ)^h)
      ((Module.finrank ℝ V+1)*h) := by
  have incl : unionTraces P h ⊆ unionFamily (fun j => (P j).val) h := by
    intro X hX
    obtain ⟨U,hu,rfl⟩ := (mem_filter.mp hX).2
    exact capUnion_mem_unionFamily P U hu
  intro L s
  have sub : (unionTraces P h).image (pull s) ⊆ (unionFamily (fun j => (P j).val) h).image (pull s) :=
    image_subset_image incl
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (union_growth (fun j => (P j).val) h L s)

end
end Vale.CompanionLarge
