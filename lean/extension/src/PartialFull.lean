import CompanionTargets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Vale.CompanionSmall
open Finset
noncomputable section
open scoped Classical

abbrev Trace {d : ℕ} {ι : Type*} [Fintype ι] (P : ι → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (g : Module.Dual ℝ (Vale.Companion.Point d)) (b : ℝ) :=
  univ.filter (fun j => b ≤ g (P j).val)

def PartialColorOracle (d : ℕ) (H : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)),
    ∃ w : Fin n → ℝ, (∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1) ∧
      4*(univ.filter (fun j => w j = 0)).card ≤ 3*n ∧
      ∀ g b, |∑ j ∈ Trace P g b, w j| ≤ H * Real.rpow (n:ℝ) (Vale.Companion.alpha d)

def FullColorOracle (d : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, ∀ P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)),
    ∃ w : Fin n → ℝ, (∀ j, w j = -1 ∨ w j = 1) ∧
      ∀ g b, |∑ j ∈ Trace P g b, w j| ≤ K * Real.rpow (n:ℝ) (Vale.Companion.alpha d)

theorem alpha_positive (d : ℕ) (hd : 2 ≤ d) : 0 < Vale.Companion.alpha d := by
  unfold Vale.Companion.alpha
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by positivity)

theorem alpha_half (d : ℕ) (hd : 2 ≤ d) : Vale.Companion.alpha d ≤ 1/2 := by
  unfold Vale.Companion.alpha
  have h : (2:ℝ)≤d := by exact_mod_cast hd
  apply (div_le_iff₀ (by positivity : 0<2*(d:ℝ))).2
  ring_nf
  linarith

/-- Reindex one arbitrary residual subfamily, rather than demanding a contiguous block. -/
theorem sum_on_label_subset {d n : ℕ}
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (Z : Finset (Fin n)) (e : Fin Z.card ≃ ↥Z)
    (w : Fin Z.card → ℝ)
    (g : Module.Dual ℝ (Vale.Companion.Point d)) (b : ℝ) :
    (∑ j ∈ Trace P g b, if hj : j ∈ Z then w (e.symm ⟨j,hj⟩) else 0) =
      ∑ i ∈ Trace (fun i => P (e i).val) g b, w i := by
  classical
  rw [sum_filter,sum_filter]
  let f (j : Fin n) : ℝ := if b≤g (P j).val then (if hj : j∈Z then w (e.symm ⟨j,hj⟩) else 0) else 0
  change (∑ j, f j) = _
  have hz : (∑ j ∈ Z, f j) = ∑ j, f j := by
    have h := sum_filter_of_ne (s:= (univ : Finset (Fin n))) (f:=f) (p:=fun j => j∈Z)
      (fun j _ hne => by by_contra hh; apply hne; simp [f,hh])
    simpa using h
  rw [←hz, sum_subtype Z (fun _=>Iff.rfl)]
  symm
  apply Fintype.sum_equiv e
  intro i
  simp [f]

/-- Strong induction on unresolved labels; no assumption on their geometry or index order. -/
theorem two_color_recursion {d : ℕ} {H K : ℝ} (hd : 2 ≤ d)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (balance : H + K * Real.rpow (3/4:ℝ) (Vale.Companion.alpha d) ≤ K)
    (oracle : PartialColorOracle d H) :
    FullColorOracle d K := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P
    by_cases zero : n = 0
    · subst n
      refine ⟨fun _ => 1, fun _ => Or.inr rfl,?_⟩
      intro g b
      simpa [Trace] using mul_nonneg hK (Real.rpow_nonneg (by norm_num : (0:ℝ)≤0) (Vale.Companion.alpha d))
    have np : 0<n := by omega
    obtain ⟨u,hvals,hsize,hu⟩ := oracle n np P
    let Z := univ.filter (fun j => u j = 0)
    have small : Z.card < n := by dsimp [Z];omega
    let e : Fin Z.card ≃ ↥Z := (Fintype.equivFinOfCardEq (by simp)).symm
    obtain ⟨v,hv,hvdis⟩ := ih Z.card small (fun j => P (e j).val)
    let extension (j : Fin n) : ℝ := if hj : j∈Z then v (e.symm ⟨j,hj⟩) else 0
    let w (j : Fin n) := u j + extension j
    refine ⟨w,?_,?_⟩
    · intro j
      by_cases hj : j∈Z
      · have hz : u j = 0 := (mem_filter.mp hj).2
        simpa [w,extension,hj,hz] using hv (e.symm ⟨j,hj⟩)
      · have hn : u j ≠ 0 := fun hz => hj (mem_filter.mpr ⟨mem_univ _,hz⟩)
        rcases hvals j with a|a|a
        · left; simp [w,extension,hj,a]
        · exact (hn a).elim
        · right; simp [w,extension,hj,a]
    intro g b
    have extBound : |∑ j ∈ Trace P g b, extension j| ≤ K * Real.rpow (Z.card:ℝ) (Vale.Companion.alpha d) := by
      rw [show (∑ j∈Trace P g b, extension j) = _ from sum_on_label_subset P Z e v g b]
      exact hvdis g b
    have hs : (Z.card:ℝ) ≤ (3/4:ℝ)*n := by
      have hh : 4*(Z.card:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hsize
      linarith
    have pow : Real.rpow (Z.card:ℝ) (Vale.Companion.alpha d) ≤
        Real.rpow (3/4:ℝ) (Vale.Companion.alpha d)*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
      change (Z.card:ℝ)^(Vale.Companion.alpha d) ≤
        (3/4:ℝ)^(Vale.Companion.alpha d)*(n:ℝ)^(Vale.Companion.alpha d)
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤3/4) (by positivity : (0:ℝ)≤(n:ℝ))]
      exact Real.rpow_le_rpow (by positivity) hs (alpha_positive d hd).le
    change |∑ j ∈ Trace P g b, (u j + extension j)| ≤ _
    rw [sum_add_distrib]
    calc
      _ ≤ |∑ j∈Trace P g b,u j| + |∑ j∈Trace P g b,extension j| := abs_add_le _ _
      _ ≤ H*Real.rpow (n:ℝ) (Vale.Companion.alpha d)+K*Real.rpow (Z.card:ℝ) (Vale.Companion.alpha d) :=
        add_le_add (hu g b) extBound
      _ ≤ K*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by
        have a := mul_le_mul_of_nonneg_left pow hK
        have c := mul_le_mul_of_nonneg_right balance (Real.rpow_nonneg (by positivity : (0:ℝ)≤n) (Vale.Companion.alpha d))
        calc
          _ ≤ H*Real.rpow (n:ℝ) (Vale.Companion.alpha d) +
              K*(Real.rpow (3/4:ℝ) (Vale.Companion.alpha d)*Real.rpow (n:ℝ) (Vale.Companion.alpha d)) := add_le_add le_rfl a
          _ = (H+K*Real.rpow (3/4:ℝ) (Vale.Companion.alpha d))*Real.rpow (n:ℝ) (Vale.Companion.alpha d) := by ring
          _ ≤ _ := c

theorem partial_to_full {d : ℕ} {H : ℝ} (hd : 2 ≤ d) (hH : 0 < H)
    (oracle : PartialColorOracle d H) :
    ∃ K : ℝ, 0 < K ∧ FullColorOracle d K := by
  let x := Real.rpow (3/4:ℝ) (Vale.Companion.alpha d)
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := by
    dsimp [x]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (alpha_positive d hd)
  let K := H/(1-x)
  have hK : 0<K := div_pos hH (by linarith)
  refine ⟨K,hK,two_color_recursion hd hH.le hK.le ?_ oracle⟩
  have he : K*(1-x)=H := div_mul_cancel₀ _ (by linarith : 1-x≠0)
  change H+K*x≤K
  linarith
end
end Vale.CompanionSmall
