import CompanionUniformTree
import CompanionBiasedLaw
import SharpPartial
import ShortWitness
namespace Vale.CompanionLarge
open Finset Vale.WindowLog
open scoped Classical
noncomputable section

/-- Same exact split-law gluing, with an arbitrary uniformly valid local probability. -/
theorem scaled_glue {Ω : Type*} [Fintype Ω] (w L R : Ω → ℝ) (good : Ω → Prop)
    [DecidablePred good] {a b c : ℝ} (hw : ∀ x, 0≤w x)
    (hL:∀ x,0≤L x) (hR:∀ x,0≤R x) (ha:0≤a) (hb:0≤b)
    (mg:c≤∑ x,if good x then w x else 0)
    (left:∀ x, good x→a≤L x) (right:∀ x, good x→b≤R x) :
    c*a*b ≤ ∑ x,w x*(L x*R x) := by
  calc
    c*a*b ≤ (∑ x,if good x then w x else 0)*(a*b) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right mg (mul_nonneg ha hb)
    _ = _ := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      by_cases hx:good x
      · simp only [if_pos hx]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (left x hx) (right x hx) hb (hL x)) (hw x)
      · simp only [if_neg hx,zero_mul]
        exact mul_nonneg (hw x) (mul_nonneg (hL x) (hR x))

theorem scaled_tests_branch {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I]
    (root : I → Finset D) (i₀ : I) (μ : I → ℝ) (k : I → ℕ)
    {b : ℕ} (rmax : ℕ) {m A : ℝ}
    (hμ : μ i₀ = m) (hm : 0 < m) (hA : 0 ≤ A) (hb : 0 < b)
    (hscale : 40*A ≤ m*Real.sqrt (b:ℝ))
    (γ:ℝ) (hγ : 0≤γ)
    (noise : ∀ (l : ℕ), b ≤ l → ∀ T : I → Finset D,
      SharedRestriction root T →
      m*(l:ℝ)/2 ≤ ((T i₀).card:ℝ) →
      ((T i₀).card:ℝ) ≤ 2*m*(l:ℝ) →
      ∀ q : ℕ, q ≤ l →
      let p := (q:ℝ)/(l:ℝ)
      γ ≤ ∑ s : D → Bool, if
        ∀ i, |∑ a ∈ T i, zcoin p (s a)| ≤ 2*A*Real.sqrt (l:ℝ)
        then iid p s else 0)
    (terminal : ∀ (l : ℕ), b ≤ l → l < 2*b → l ≤ rmax → ∀ T : I → Finset D,
      SharedRestriction root T →
      (∀ i, |((T i).card:ℝ)-(l:ℝ)*μ i| ≤ 20*A*Real.sqrt (l:ℝ)) →
      γ ≤ satMass (Fin l) T k)
    (tree : Tree) (balanced : tree.Balanced b) (hmax : tree.colours ≤ rmax) (T : I → Finset D)
    (restrict : SharedRestriction root T)
    (errs : ∀ i, |((T i).card:ℝ) - tree.colours*μ i| ≤
        20*A*Real.sqrt tree.colours) :
    γ^tree.nodes ≤ satMass (Fin tree.colours) T k := by
  classical
  induction tree generalizing T with
  | leaf l =>
    change γ^1 ≤ satMass (Fin l) T k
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
    have wg : γ ≤ ∑ s : D → Bool, if Good s then iid p s else 0 :=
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
    change γ^(l.nodes+r.nodes+1) ≤ satMass (Fin (l.colours+r.colours)) T k
    simp only [pow_succ, pow_add]
    rw [satMass_split _ _ hL hR T k]
    rw [show γ^l.nodes*γ^r.nodes*γ =
      γ*γ^l.nodes*γ^r.nodes by ring]
    have gl := scaled_glue (iid p)
      (fun s => satMass (Fin l.colours) (part T s true) k)
      (fun s => satMass (Fin r.colours) (part T s false) k) Good
      (fun s => Finset.prod_nonneg (fun j _ => by cases h : s j <;> simp [coin, hp,hp1]))
      (fun _ => satMass_nonneg _ _) (fun _ => satMass_nonneg _ _)
      (show 0 ≤ γ^l.nodes by positivity) (show 0 ≤ γ^r.nodes by positivity) wg
      (fun s g => il balanced.1 ((Nat.le_add_right _ _).trans hmax) _ (sharedRestriction_part restrict s true) (stable s g).1)
      (fun s g => ir balanced.2.1 ((Nat.le_add_left _ _).trans hmax) _ (sharedRestriction_part restrict s false) (stable s g).2)
    simpa only [p,n,Nat.cast_add] using gl


end
end Vale.CompanionLarge
