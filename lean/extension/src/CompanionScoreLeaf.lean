import CompanionUniformTree
import CompanionLarge

/-! The score guard used by the paper is exactly a family of fixed
integer count tests on its active traces. The leaf-tail implication below
retains the original score coefficient, while using the local score only
for its statistical bound. -/
namespace Vale.CompanionLarge
open Finset Vale.WindowLog Vale.WindowUpper
open Classical
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- Active traces only; all others have original score <g even at zero hits. -/
def activeTraces {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) (lam g : ℝ) :
    Finset (Finset (Fin n)) :=
  F.filter (fun H => g ≤ eta (r:ℝ) lam * (H.card:ℝ)/r)

def activeTest {n : ℕ} {F : Finset (Finset (Fin n))} {r : ℕ} {lam g : ℝ}
    (i : ↥(activeTraces F r lam g)) : Finset (Fin n) := i.val

def activeBudget {n : ℕ} {F : Finset (Finset (Fin n))} {r : ℕ} {lam g : ℝ}
    (i : ↥(activeTraces F r lam g)) : ℕ :=
  ⌊(eta (r:ℝ) lam * (i.val.card:ℝ)/r - g)/lam⌋₊

theorem floor_score_iff {x g lam : ℝ} {k : ℕ}
    (hl : 0 < lam) (hx : g ≤ x) :
    ⌊(x-g)/lam⌋₊ < k ↔ x-lam*(k:ℝ) < g := by
  rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx) hl.le), div_lt_iff₀ hl]
  constructor <;> intro h <;> linarith

/-- Equivalence on the actual unconditioned root word, without any
probabilistic assumptions. -/
theorem active_sat_iff {n r : ℕ} (F : Finset (Finset (Fin n))) {lam g : ℝ}
    (hl : 0 < lam) (w : Fin n → Fin r) :
    Sat (activeTest (F:=F) (r:=r) (lam:=lam) (g:=g)) activeBudget w ↔
      ∀ H ∈ F, ∀ c : Fin r, score H c w lam < g := by
  constructor
  · intro sat H hH c
    by_cases h : g ≤ eta (r:ℝ) lam*(H.card:ℝ)/r
    · let i : ↥(activeTraces F r lam g) := ⟨H,mem_filter.mpr ⟨hH,h⟩⟩
      have hk := sat i c
      exact (floor_score_iff hl h).mp hk
    · unfold score
      have hnon := mul_nonneg hl.le (Nat.cast_nonneg (hits H c w))
      linarith [lt_of_not_ge h]
  · intro good i c
    obtain ⟨hH,h⟩ := mem_filter.mp i.property
    exact (floor_score_iff hl h).mpr (good i.val hH c)

/-- Uniform root-to-leaf drift bound. The size of the ambient trace family
does not enter the estimate. -/
theorem score_drift_bound {m N l b A η₀ η₁ Δ : ℝ}
    (hl : 0 < l) (hb : 0 ≤ b) (hbl : b ≤ l) (hN : 0 ≤ N)
    (he : 0 ≤ η₀) (heta : η₀ ≤ η₁) (hΔ : 0 ≤ Δ)
    (scale : 20*A*η₀ ≤ Δ*Real.sqrt b)
    (close : |N-l*m| ≤ 20*A*Real.sqrt l) :
    η₀*m ≤ η₁*N/l+Δ := by
  have sc : 20*A*η₀ ≤ Δ*Real.sqrt l :=
    scale.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbl) hΔ)
  have hmul := mul_le_mul_of_nonneg_right sc (Real.sqrt_nonneg l)
  have hE : (20*A*Real.sqrt l)*η₀ ≤ Δ*l := by
    calc
      _ = (20*A*η₀)*Real.sqrt l := by ring
      _ ≤ (Δ*Real.sqrt l)*Real.sqrt l := hmul
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hl.le]
  have lo := (abs_le.mp close).1
  have e := mul_le_mul_of_nonneg_right lo he
  have H : l*(η₀*m) ≤ η₁*N+Δ*l := by
    nlinarith only [e,hE,mul_le_mul_of_nonneg_right heta hN]
  have H' : η₀*m ≤ (η₁*N+Δ*l)/l := (le_div_iff₀ hl).mpr (by simpa [mul_comm] using H)
  convert H' using 1
  field_simp

theorem scoreLeaf_avg_mass {n r : ℕ} (S : Finset (Fin n → Fin r)) :
    avg (fun w => if w ∈ S then (1:ℝ) else 0) = mass S := by
  unfold avg mass
  rw [sum_ite_mem,univ_inter]
  simp

/-- Given the actual one-colour score event bound, a union only over
colours (not over traces) suffices at a terminal block. -/
theorem terminal_from_score_tail {n l : ℕ} {I : Type*} [Fintype I]
    (U : I → Finset (Fin n)) (κ : I → ℝ) {lam g Δ K : ℝ}
    (hl : 0 < l) (hlam : 0 < lam) (active : ∀ i, g ≤ κ i)
    (hK : 0 ≤ K)
    (cmp : ∀ i, κ i ≤ eta (l:ℝ) lam*((U i).card:ℝ)/l+Δ)
    (tail : ∀ c : Fin l, avg (fun w : Fin n → Fin l =>
       if ∃ i, g-Δ ≤ score (U i) c w lam then (1:ℝ) else 0) ≤ K)
    (small : (l:ℝ)*K ≤ 1/2) :
    (1/2:ℝ) ≤ satMass (Fin l) U (fun i => ⌊(κ i-g)/lam⌋₊) := by
  classical
  let k (i : I) := ⌊(κ i-g)/lam⌋₊
  let G : Finset (Fin n → Fin l) := univ.filter (Sat U k)
  let W (c : Fin l) := univ.filter (fun w : Fin n → Fin l =>
    ∃ i, g-Δ ≤ score (U i) c w lam)
  have gm : satMass (Fin l) U k = mass G := by simp [satMass, uniformAvg, G, mass]
  have comp : 1-mass G = mass Gᶜ := by
    unfold mass
    have h : (Gᶜ.card:ℝ) + G.card = (l:ℝ)^n := by
      exact_mod_cast (by simpa using G.card_compl_add_card : Gᶜ.card+G.card = l^n)
    have hp : (0:ℝ)<(l:ℝ)^n := pow_pos (Nat.cast_pos.mpr hl) _
    field_simp
    linarith
  have incl : Gᶜ ⊆ univ.biUnion W := by
    intro w hw
    have bad : ¬Sat U k w := fun h => mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp only [Sat, not_forall, not_lt] at bad
    obtain ⟨i,c,hic⟩ := bad
    have notgood : ¬ κ i-lam*(hits (U i) c w:ℝ) < g := fun h =>
      (not_lt_of_ge hic) ((floor_score_iff hlam (active i)).mpr h)
    have H : g-Δ ≤ score (U i) c w lam := by
      unfold score
      linarith [le_of_not_gt notgood,cmp i]
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨i,H⟩⟩⟩
  have hb : mass Gᶜ ≤ (l:ℝ)*K := by
    apply (massMono incl).trans
    apply (massBiUnion _ _).trans
    calc
      _ ≤ ∑ _c : Fin l, K := sum_le_sum (fun c _ => by
        rw [← scoreLeaf_avg_mass]
        simpa [W] using tail c)
      _ = _ := by simp
  rw [← comp, ← gm] at hb
  change (1/2:ℝ) ≤ satMass (Fin l) U k
  linarith

end
end Vale.CompanionLarge
