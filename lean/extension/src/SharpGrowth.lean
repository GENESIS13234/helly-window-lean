import HalfspaceGrowth

namespace Vale.CompanionPacking
open Finset
noncomputable section
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- On a finite labelled list, the complement of every strict halfspace trace
is another strict halfspace trace, by an arbitrarily small shift. -/
theorem halfspace_compl {N : ℕ} (P : Fin N → V) (A : Finset (Fin N))
    (hA : A ∈ halfspaceFamily P) : univ \ A ∈ halfspaceFamily P := by
  classical
  by_cases he : A.Nonempty
  · obtain ⟨f,b,hf⟩ := (mem_halfspaceFamily P A).mp hA
    let D := A.image (fun j => f (P j)-b)
    have hD : D.Nonempty := he.image _
    let m := D.min' hD
    have hm : 0 < m := by
      have hmem := min'_mem D hD
      obtain ⟨j,hj,eq⟩ := mem_image.mp hmem
      dsimp [m]
      rw [←eq]
      exact sub_pos.mpr ((hf j).mp hj)
    apply (mem_halfspaceFamily P _).mpr
    refine ⟨-f,-b-m/2,?_⟩
    intro j
    simp
    constructor
    · intro hj
      have hle : f (P j) ≤ b := le_of_not_gt (mt (hf j).mpr hj)
      linarith
    · intro hj hja
      have hmin : m ≤ f (P j)-b := min'_le D _ (mem_image.mpr ⟨j,hja,rfl⟩)
      linarith
  · have hzero : A = ∅ := not_nonempty_iff_eq_empty.mp he
    simpa [hzero] using full_halfspace P

/-- Anchor-absent subfamily loses one dimension whenever the whole family
is closed under complements. This is purely finite combinatorics. -/
theorem anchor_vc_drop {N d : ℕ} (F : Finset (Finset (Fin N))) (a : Fin N)
    (compl : ∀ A ∈ F, univ \ A ∈ F) (bound : F.vcDim ≤ d+1) :
    (F.filter (fun A => a ∉ A)).vcDim ≤ d := by
  classical
  let G := F.filter (fun A => a ∉ A)
  apply Finset.sup_le
  intro S hS
  have sh : G.Shatters S := mem_shatterer.mp hS
  have haS : a ∉ S := by
    intro ha
    obtain ⟨A,hA,hI⟩ := sh (singleton_subset_iff.mpr ha)
    have hmem : a ∈ S ∩ A := by rw [hI]; simp
    exact (mem_filter.mp hA).2 (mem_inter.mp hmem).2
  have extend : F.Shatters (insert a S) := by
    intro T hT
    by_cases ha : a ∈ T
    · obtain ⟨A,hA,hI⟩ := sh (sdiff_subset : S \ T ⊆ S)
      refine ⟨univ \ A,compl A (mem_filter.mp hA).1,?_⟩
      ext j
      have hI' : (j ∈ S ∧ j ∈ A) ↔ (j ∈ S ∧ j ∉ T) := by
        simpa only [mem_inter,mem_sdiff] using Iff.of_eq (congrArg (fun Z : Finset (Fin N) => j ∈ Z) hI)
      have ht : j ∈ T → j = a ∨ j ∈ S := fun hj => mem_insert.mp (hT hj)
      have haA := (mem_filter.mp hA).2
      simp only [mem_inter,mem_insert,mem_sdiff,mem_univ,true_and]
      by_cases eq : j = a
      · subst j; simp [ha,haA]
      · tauto
    · have Tsub : T ⊆ S := by
        intro j hj
        rcases mem_insert.mp (hT hj) with eq | hjs
        · exact False.elim (ha (eq ▸ hj))
        · exact hjs
      obtain ⟨A,hA,hI⟩ := sh Tsub
      refine ⟨A,(mem_filter.mp hA).1,?_⟩
      ext j
      have hI' : (j ∈ S ∧ j ∈ A) ↔ j ∈ T := by
        simpa only [mem_inter] using Iff.of_eq (congrArg (fun Z : Finset (Fin N) => j ∈ Z) hI)
      have haA := (mem_filter.mp hA).2
      simp only [mem_inter,mem_insert]
      by_cases eq : j = a
      · subst j; simp [ha,haA]
      · tauto
  have hl := extend.card_le_vcDim.trans bound
  rw [card_insert_of_notMem haS] at hl
  omega

theorem anchor_card_double {N : ℕ} (F : Finset (Finset (Fin N))) (a : Fin N)
    (compl : ∀ A ∈ F, univ \ A ∈ F) :
    F.card ≤ 2*(F.filter (fun A => a ∉ A)).card := by
  classical
  let G := F.filter (fun A => a ∉ A)
  let H := F.filter (fun A => a ∈ A)
  have cle : H.card ≤ G.card := by
    apply card_le_card_of_injOn (fun A : Finset (Fin N) => univ \ A)
    · intro A hA
      have hm := mem_filter.mp hA
      exact mem_filter.mpr ⟨compl A hm.1,by simp [hm.2]⟩
    · intro A _ B _ he
      ext j
      have he' : j ∉ A ↔ j ∉ B := by
        simpa only [mem_sdiff,mem_univ,true_and] using
          (Iff.of_eq (congrArg (fun Z : Finset (Fin N) => j ∈ Z) he))
      tauto
  have hs : F.card = H.card+G.card := by
    symm
    exact card_filter_add_card_filter_not _
  change F.card ≤ 2*G.card
  omega

/-- Sharp trace-growth exponent d (constant not optimized), obtained from
the anchor split, not the coarser unrestricted Sauer exponent d+1. -/
theorem halfspace_sharp_card {N : ℕ} (P : Fin N → V) :
    (halfspaceFamily P).card ≤ 2*(Module.finrank ℝ V+1)*(N+1)^(Module.finrank ℝ V) := by
  classical
  by_cases hN : 0 < N
  · let a : Fin N := ⟨0,hN⟩
    have hd := anchor_vc_drop (halfspaceFamily P) a (halfspace_compl P)
      (halfspace_vcDim P)
    have hc := vc_polynomial_card _ hd
    have hdouble := anchor_card_double (halfspaceFamily P) a (halfspace_compl P)
    exact hdouble.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hc)
  · have hzero : N = 0 := by omega
    subst N
    have h : (halfspaceFamily P).card ≤ 1 := by
      calc
        _ ≤ (univ : Finset (Finset (Fin 0))).card := card_le_univ _
        _ = 1 := by simp
    exact h.trans (by simp; omega)

theorem halfspace_sharp_growth {N : ℕ} (P : Fin N → V) :
    PolynomialGrowth (halfspaceFamily P) (2*(Module.finrank ℝ V+1)) (Module.finrank ℝ V) := by
  intro L s
  have h := (card_le_card (halfspace_pull P s)).trans (halfspace_sharp_card (P ∘ s))
  exact_mod_cast h

end
end Vale.CompanionPacking
