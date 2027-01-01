import Vale.WindowLog

/-! Conditional rare-success tree assembly, using the actual finite uniform
colouring law and the exact existing split-law mixture. The statistical
uniform split and terminal-block estimates are explicit hypotheses. -/
namespace Vale.CompanionLarge
open Finset
open Vale.WindowLog
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- Restrict every test at once to the same label subset. -/
def SharedRestriction {D I : Type*} [DecidableEq D]
    (root T : I → Finset D) : Prop :=
  ∃ A : Finset D, ∀ i, T i = root i ∩ A

theorem sharedRestriction_root {D I : Type*} [Fintype D] [DecidableEq D]
    (T : I → Finset D) : SharedRestriction T T :=
  ⟨univ, fun _ => by simp⟩

theorem sharedRestriction_part {D I : Type*} [DecidableEq D]
    {root T : I → Finset D} (h : SharedRestriction root T)
    (s : D → Bool) (v : Bool) : SharedRestriction root (part T s v) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A.filter (fun j => s j = v),?_⟩
  intro i
  ext j
  simp [part,hA,and_assoc]

/-- A rate-independent population condition obtained from the absolute
count-error invariant. In particular there is no bound on m in terms of b. -/
theorem uniform_tree_population {m A N b l : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hbl : b ≤ l)
    (hscale : 40*A ≤ m*Real.sqrt b)
    (herr : |N-l*m| ≤ 20*A*Real.sqrt l) :
    m*l/2 ≤ N ∧ N ≤ 2*m*l := by
  have hl : 0 ≤ l := hb.trans hbl
  have hs : 40*A ≤ m*Real.sqrt l :=
    hscale.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbl) hm)
  have hmul := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg l)
  have hsq := Real.sq_sqrt hl
  have hE : 40*A*Real.sqrt l ≤ m*l := by
    calc
      _ ≤ (m*Real.sqrt l)*Real.sqrt l := hmul
      _ = _ := by rw [mul_assoc, ← pow_two, hsq]
  obtain ⟨lo,hi⟩ := abs_le.mp herr
  have hml := mul_nonneg hm hl
  constructor <;> linarith only [lo,hi,hE,hml]

/-- Exact rare-success assembly with uniform test noise and local terminal
mass hypotheses. They are needed only for common restrictions of the original
test family, not for arbitrary new families. -/
theorem uniform_tests_branch {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I]
    (root : I → Finset D) (i₀ : I) (μ : I → ℝ) (k : I → ℕ)
    {b : ℕ} (rmax : ℕ) {m A : ℝ}
    (hμ : μ i₀ = m) (hm : 0 < m) (hA : 0 ≤ A) (hb : 0 < b)
    (hscale : 40*A ≤ m*Real.sqrt (b:ℝ))
    (noise : ∀ (l : ℕ), b ≤ l → ∀ T : I → Finset D,
      SharedRestriction root T →
      m*(l:ℝ)/2 ≤ ((T i₀).card:ℝ) →
      ((T i₀).card:ℝ) ≤ 2*m*(l:ℝ) →
      ∀ q : ℕ, q ≤ l →
      let p := (q:ℝ)/(l:ℝ)
      (1/2:ℝ) ≤ ∑ s : D → Bool, if
        ∀ i, |∑ a ∈ T i, zcoin p (s a)| ≤ 2*A*Real.sqrt (l:ℝ)
        then iid p s else 0)
    (terminal : ∀ (l : ℕ), b ≤ l → l < 2*b → l ≤ rmax → ∀ T : I → Finset D,
      SharedRestriction root T →
      (∀ i, |((T i).card:ℝ)-(l:ℝ)*μ i| ≤ 20*A*Real.sqrt (l:ℝ)) →
      (1/2:ℝ) ≤ satMass (Fin l) T k)
    (tree : Tree) (balanced : tree.Balanced b) (hmax : tree.colours ≤ rmax) (T : I → Finset D)
    (restrict : SharedRestriction root T)
    (errs : ∀ i, |((T i).card:ℝ) - tree.colours*μ i| ≤
        20*A*Real.sqrt tree.colours) :
    (1/2:ℝ)^tree.nodes ≤ satMass (Fin tree.colours) T k := by
  classical
  induction tree generalizing T with
  | leaf l =>
    change (1/2:ℝ)^1 ≤ satMass (Fin l) T k
    rw [pow_one]
    exact terminal l balanced.1 balanced.2 hmax T restrict errs
  | split l r il ir =>
    let n := l.colours+r.colours
    let p := (l.colours:ℝ)/(n:ℝ)
    have hL : 0 < l.colours := hb.trans_le (Tree.colours_ge balanced.1)
    have hR : 0 < r.colours := hb.trans_le (Tree.colours_ge balanced.2.1)
    have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [n]; omega)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := by
      apply (div_le_iff₀ hn).mpr
      dsimp [n]
      push_cast
      linarith
    have hbn : b ≤ n := Tree.colours_ge balanced
    have pop := uniform_tree_population hm.le (Nat.cast_nonneg b)
      (Nat.cast_le.mpr hbn) hscale
      (show |((T i₀).card:ℝ)-(n:ℝ)*m| ≤ 20*A*Real.sqrt (n:ℝ) by
        rw [← hμ]
        exact errs i₀)
    let Good (s : D → Bool) := ∀ i, |∑ a ∈ T i, zcoin p (s a)| ≤ 2*A*Real.sqrt n
    have wg : 1/2 ≤ ∑ s : D → Bool, if Good s then iid p s else 0 :=
      noise n hbn T restrict pop.1 pop.2 l.colours (Nat.le_add_right _ _)
    have rel := balanced.2.2
    have bounds (q : ℕ) (low : n ≤ 3*q) (hi : 3*q ≤ 2*n) :
        (n:ℝ)/3 ≤ q ∧ (q:ℝ) ≤ 2*n/3 := by
      have lo' : (n:ℝ) ≤ 3*q := by exact_mod_cast low
      have hi' : 3*(q:ℝ) ≤ 2*n := by exact_mod_cast hi
      constructor <;> linarith
    have ll := bounds _ rel.1.1 rel.1.2
    have rr := bounds _ rel.2.1 rel.2.2
    have stable (s : D → Bool) (g : Good s) := split_stable T s μ A n l.colours r.colours
      hn ll.1 ll.2 rr.1 rr.2 (by simp [n]) hA errs g
    change (1/2:ℝ)^(l.nodes+r.nodes+1) ≤ satMass (Fin (l.colours+r.colours)) T k
    simp only [pow_succ, pow_add]
    rw [satMass_split _ _ hL hR T k]
    rw [show (1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes*(1/2:ℝ) =
      (1/2:ℝ)*(1/2:ℝ)^l.nodes*(1/2:ℝ)^r.nodes by ring]
    have gl := glue (iid p)
      (fun s => satMass (Fin l.colours) (part T s true) k)
      (fun s => satMass (Fin r.colours) (part T s false) k) Good
      (fun s => Finset.prod_nonneg (fun j _ => by cases h : s j <;> simp [coin, hp,hp1]))
      (fun _ => satMass_nonneg _ _) (fun _ => satMass_nonneg _ _)
      (show 0 ≤ (1/2:ℝ)^l.nodes by positivity) (show 0 ≤ (1/2:ℝ)^r.nodes by positivity) wg
      (fun s g => il balanced.1 ((Nat.le_add_right _ _).trans hmax) _ (sharedRestriction_part restrict s true) (stable s g).1)
      (fun s g => ir balanced.2.1 ((Nat.le_add_left _ _).trans hmax) _ (sharedRestriction_part restrict s false) (stable s g).2)
    simpa only [p,n,Nat.cast_add] using gl

/-- Uniform rare-success log assembly at the original root. This is an
exact implication from two local statistical estimates, NOT the growing
tolerance upper theorem by itself. -/
theorem uniform_tests_log {n r b : ℕ} {I : Type*} [Fintype I] (i₀ : I)
    (T : I → Finset (Fin n)) (k : I → ℕ)
    (hfull : T i₀ = univ) (hb : 0 < b) (hbr : b ≤ r)
    (m A : ℝ) (hm : 0 < m) (hA : 0 ≤ A) (hn : (n:ℝ)/(r:ℝ)=m)
    (hscale : 40*A ≤ m*Real.sqrt (b:ℝ))
    (noise : ∀ (l : ℕ), b ≤ l → ∀ U : I → Finset (Fin n),
      SharedRestriction T U →
      m*(l:ℝ)/2 ≤ ((U i₀).card:ℝ) →
      ((U i₀).card:ℝ) ≤ 2*m*(l:ℝ) →
      ∀ q : ℕ, q ≤ l →
      let p := (q:ℝ)/(l:ℝ)
      (1/2:ℝ) ≤ ∑ s : Fin n → Bool, if
        ∀ i, |∑ a ∈ U i, zcoin p (s a)| ≤ 2*A*Real.sqrt (l:ℝ)
        then iid p s else 0)
    (terminal : ∀ (l : ℕ), b ≤ l → l < 2*b → l ≤ r → ∀ U : I → Finset (Fin n),
      SharedRestriction T U →
      (∀ i, |((U i).card:ℝ)-(l:ℝ)*(((T i).card:ℝ)/r)| ≤ 20*A*Real.sqrt (l:ℝ)) →
      (1/2:ℝ) ≤ satMass (Fin l) U k) :
    0 < satMass (Fin r) T k ∧ -Real.log (satMass (Fin r) T k) ≤ 2*Real.log 2*(r:ℝ)/b := by
  classical
  let μ (i : I) := ((T i).card:ℝ)/(r:ℝ)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (hb.trans_le hbr)
  have full : μ i₀ = m := by simpa [μ,hfull] using hn
  obtain ⟨tree,ht,bal⟩ := balancedTree b hb r hbr
  have root (i : I) : |((T i).card:ℝ)-(tree.colours:ℝ)*μ i| ≤
      20*A*Real.sqrt tree.colours := by
    rw [ht, show (r:ℝ)*μ i = (T i).card by dsimp [μ]; field_simp]
    simp
    positivity
  have H := uniform_tests_branch T i₀ μ k r full hm hA hb hscale noise terminal
    tree bal ht.le T (sharedRestriction_root T) root
  subst r
  exact large_block_log bal hb H

end
end Vale.CompanionLarge
