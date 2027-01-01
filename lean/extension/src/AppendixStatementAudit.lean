import Vale.AppendixProduct

/-! Independent paper-facing target. It uses direct cap-filtered traces,
two selection maps with all (2h) tags distinct, and the literal mass
normalization. The verified equivalence below checks the implementation
target without relying on a choice of a particular trace representation.
-/
namespace Vale
open Finset
noncomputable section

private def paperTrace {V : Type*} {N : ℕ} (E : Set V) (P : Fin N → ↥E)
    (A : V → Prop) : Finset (Fin N) := by
  classical exact univ.filter (fun j => A (P j).val)

private theorem paperTrace_mem {V : Type*} {N : ℕ} (E : Set V)
    (P : Fin N → ↥E) (A : V → Prop) (j : Fin N) :
    j ∈ paperTrace E P A ↔ A (P j).val := by
  classical simp [paperTrace]

/-- Literal Appendix A conclusion: each coordinate has two occurrence
tags, all distinct globally, and each independent choice covers. -/
private def PaperBox {V : Type*} {h L : ℕ} (E : Set V)
    (H : Fin L → Fin h → V → Prop) : Prop :=
  ∃ a b : Fin h → Fin L,
    Function.Injective a ∧ Function.Injective b ∧
    (∀ i j,a i ≠ b j) ∧
    ∀ s : Fin h → Bool, ∀ x ∈ E, ∃ i,H (if s i then b i else a i) i x

private theorem paperBox_iff {V : Type*} {h L : ℕ} (E : Set V)
    (H : Fin L → Fin h → V → Prop) :
    PaperBox E H ↔
      ∃ box : Fin h → Bool → Fin L,
        Function.Injective (fun p : Fin h × Bool => box p.1 p.2) ∧
        ∀ c : Fin h → Bool, ∀ x ∈ E, ∃ i,H (box i (c i)) i x := by
  constructor
  · rintro ⟨a,b,ia,ib,cross,cov⟩
    let box (i : Fin h) (c : Bool) := if c then b i else a i
    refine ⟨box,?_,cov⟩
    rintro ⟨i,c⟩ ⟨j,d⟩ eq
    cases c <;> cases d
    · have he : a i = a j := by simpa [box] using eq
      exact congrArg (fun k => (k,false)) (ia he)
    · have he : a i = b j := by simpa [box] using eq
      exact False.elim (cross i j he)
    · have he : b i = a j := by simpa [box] using eq
      exact False.elim (cross j i he.symm)
    · have he : b i = b j := by simpa [box] using eq
      exact congrArg (fun k => (k,true)) (ib he)
  · rintro ⟨box,inj,cov⟩
    let a (i : Fin h) := box i false
    let b (i : Fin h) := box i true
    refine ⟨a,b,?_,?_,?_,?_⟩
    · intro i j eq
      exact congrArg Prod.fst (inj (show box (i,false).1 (i,false).2 =
        box (j,false).1 (j,false).2 from eq))
    · intro i j eq
      exact congrArg Prod.fst (inj (show box (i,true).1 (i,true).2 =
        box (j,true).1 (j,true).2 from eq))
    · intro i j eq
      have e := congrArg Prod.snd (inj (show box (i,false).1 (i,false).2 =
        box (j,true).1 (j,true).2 from eq))
      exact Bool.false_ne_true e
    · intro s x hx
      obtain ⟨i,hi⟩ := cov s x hx
      refine ⟨i,?_⟩
      cases hsi : s i <;> simpa only [hsi,a,b,Bool.false_eq_true,if_false,if_true] using hi

/-- Paper-facing statement (no introduced trace parameter). Fin L gives
the L distinct occurrence tags, even for identical covers. -/
def AppendixAPaperStatement : Prop :=
  ∀ h : ℕ, 0 < h → ∃ L : ℕ, 2 ≤ L ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    ∀ (E : Set V), E.Nonempty → RestrictedHelly E h →
    ∀ (N : ℕ), 0 < N →
    ∀ (P : Fin N → ↥E) (H : Fin L → Fin h → V → Prop)
      (B : Fin h → Finset (Fin N)) (b : Fin h → ℝ) (γ : ℝ),
      0 < γ → (∑ j,b j=1) → (∀ j,1/(2*(h:ℝ)) ≤ b j) →
      (((h:ℝ)+2)^2*γ < 1/(4*(h:ℝ))) →
      (∀ a i, IsWindowCap E (H a i)) →
      (∀ a x, x ∈ E → ∃ i,H a i x) →
      (∀ a i, B i ⊆ paperTrace E P (H a i)) →
      (∀ a i, ((paperTrace E P (H a i)).card:ℝ)/(N:ℝ) ≤ b i+γ) →
      (∀ a i, (((paperTrace E P (H a i)) \ B i).card:ℝ)/(N:ℝ) ≤ γ) →
      PaperBox E H

theorem appendixStatementAlignment :
    AppendixAProductExactTarget ↔ AppendixAPaperStatement := by
  constructor
  · intro pr h hh
    obtain ⟨L,hL,p⟩ := pr h hh
    refine ⟨L,hL,?_⟩
    intro V _ _ _ E ne he N hN P H B b γ hg mass low tiny cap cov inner upper loss
    exact (paperBox_iff E H).mpr (p V E ne he N hN P H
      (fun a i => paperTrace E P (H a i)) B b γ hg mass low tiny cap cov
      (fun a i j => paperTrace_mem E P (H a i) j) inner upper loss)
  · intro pr h hh
    obtain ⟨L,hL,p⟩ := pr h hh
    refine ⟨L,hL,?_⟩
    intro V _ _ _ E ne he N hN P H T B b γ hg mass low tiny cap cov trace inner upper loss
    have eq (a : Fin L) (i : Fin h) : paperTrace E P (H a i) = T a i := by
      ext j
      exact (paperTrace_mem E P (H a i) j).trans (trace a i j).symm
    exact (paperBox_iff E H).mp (p V E ne he N hN P H B b γ hg mass low tiny cap cov
      (fun a i => by rw [eq]; exact inner a i)
      (fun a i => by rw [eq]; exact upper a i)
      (fun a i => by rw [eq]; exact loss a i))

theorem appendixAPaper : AppendixAPaperStatement :=
  appendixStatementAlignment.mp appendixAProductExact

end
end Vale

#print axioms Vale.appendixProductAbstract
#print axioms Vale.appendixAProduct
#print axioms Vale.appendixAProductExact
#print axioms Vale.appendixStatementAlignment
#print axioms Vale.appendixAPaper
