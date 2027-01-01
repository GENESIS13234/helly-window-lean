import RandomPairLargeGrid
import CompanionBinomialInterval
namespace Vale.CompanionSmall
open Finset
open scoped InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

/-- Full-trace rejection has a positive lower probability at every fixed
multiple of sqrt(n). Reuse the exact binomial short-interval estimate,
not a normal approximation. -/
theorem bounded_sign_cap :
    ∀ D:ℝ,0<D→∃ c:ℝ,0<c ∧ c≤1 ∧ ∃ n₀:ℕ,∀ n≥n₀,∀ {d:ℕ}
      (x:Fin n→ED d) (L:ℝ), L≤D*Real.sqrt n →
      signCapProbability x L ≤ 1-c := by
  intro D hD
  obtain ⟨c,hc,hbin⟩ := Vale.CompanionLarge.bin_mass_lower_tail
  let Bmax := (D+4)^2
  let c' := min (c/Real.sqrt (1+Bmax)*Real.exp (-Bmax)) 1
  have hc':0<c' := lt_min (by dsimp [Bmax];positivity) zero_lt_one
  refine ⟨c',hc',min_le_right _ _,⌈(D+4)^2⌉₊,?_⟩
  intro n hn d x L hL
  have hN : (D+4)^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hnpos : (0:ℝ)<n := (by positivity : 0<(D+4)^2).trans_le hN
  have hn0 : 0<n := by exact_mod_cast hnpos
  have hsqrt : D+4≤Real.sqrt (n:ℝ) := by
    have h := Real.sqrt_le_sqrt hN
    rwa [Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith)] at h
  let A := ((n:ℝ)-D*Real.sqrt n-2)/2
  let k := ⌊A⌋₊
  have h1 : 1≤A := by
    have hsq := Real.sq_sqrt hnpos.le
    have hm := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (n:ℝ))
    dsimp [A]
    nlinarith
  have hkpos : 0<k := by
    have hh : (1:ℕ)≤k := by
      dsimp [k]
      exact (Nat.le_floor_iff (by linarith : 0≤A)).mpr (by simpa using h1)
    omega
  have hklo : A<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkhi : (k:ℝ)≤A := Nat.floor_le (by linarith)
  let p := (k:ℝ)/n
  have hp : 0<p := by dsimp [p];positivity
  have hp2 : p≤1/2 := by
    dsimp [p]
    rw [div_le_iff₀ hnpos]
    dsimp [A] at hkhi
    nlinarith [mul_nonneg hD.le (Real.sqrt_nonneg (n:ℝ))]
  have hkN : k≤n := by
    have h := (div_le_iff₀ hnpos).mp hp2
    exact_mod_cast (show (k:ℝ)≤n by linarith)
  let B := (n:ℝ)*Vale.CompanionLarge.bernoulliKL p (1/2)
  have hB0 : 0≤B := by
    have h := Vale.CompanionLarge.kl_ge_sqrt hp hp2 (by norm_num : (1:ℝ)/2<1)
    apply mul_nonneg hnpos.le
    exact (show (0:ℝ)≤(1/2:ℝ)*(1-Real.sqrt (p/(1/2)))^2 by positivity).trans h
  have hB : B≤Bmax := by
    have h := mul_le_mul_of_nonneg_left
      (Vale.CompanionLarge.bernoulliKL_le_chisq hp.le (hp2.trans (by norm_num))
        (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)) hnpos.le
    change B≤_ at h
    have he : (n:ℝ)*((p-1/2)^2/((1/2)*(1-1/2))) = ((n:ℝ)-2*k)^2/n := by
      dsimp [p]
      field_simp
      ring
    rw [he] at h
    apply h.trans
    apply (div_le_iff₀ hnpos).mpr
    have hA : (n:ℝ)-2*k≤D*Real.sqrt n+4 := by dsimp [A] at hklo;linarith
    have hnon : 0≤(n:ℝ)-2*k := by
      have h' := (div_le_iff₀ hnpos).mp hp2;linarith
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn0
    have hs1 : 1≤Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hsB : (n:ℝ)-2*k≤(D+4)*Real.sqrt n := by nlinarith
    have hh := pow_le_pow_left₀ hnon hsB 2
    rw [mul_pow,Real.sq_sqrt hnpos.le] at hh
    exact hh
  have hprob : c' ≤ Vale.WindowLower.marginalLow n k (1:Fin 2) := by
    rw [Vale.CompanionLarge.marginalLow_eq_binMass_sum (by decide) hkN]
    have h := hbin n k hkpos hn0 (1/2) hp2 le_rfl
    change c/Real.sqrt (1+B)*Real.exp (-B)≤_ at h
    apply (min_le_left _ _).trans
    apply le_trans _ h
    apply mul_le_mul
    · exact div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt (by linarith))
    · exact Real.exp_le_exp.mpr (by linarith)
    · positivity
    · positivity
  classical
  let Good := univ.filter (fun w:Fin n→Bool=>
    |∑ i,(if w i then (1:ℝ) else -1)|≤L ∧
      ∀ θ:ED d,‖θ‖≤1→∀ t:ℝ,
        |projectedCumulative (fun i=>if w i then (1:ℝ) else -1) (fun i=>⟪θ,x i⟫_ℝ) t|≤L)
  let Low := univ.filter (fun w:Fin n→Fin 2=>Vale.WindowLower.occ w 1≤k)
  let e : (Fin n→Fin 2) ≃ (Fin n→Bool) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv
  have hbad (w:Low) : e w.val∈Goodᶜ := by
    rw [mem_compl]
    intro hwgood
    have h := (mem_filter.mp hwgood).2.1
    have hs : (∑ i, (if e w.val i then (1:ℝ) else -1)) =
        2*(Vale.WindowLower.occ w.val (1:Fin 2):ℝ)-n := by
      unfold Vale.WindowLower.occ
      have hterm (i:Fin n) : (if e w.val i then (1:ℝ) else -1)=
          2*(if w.val i=1 then (1:ℝ) else 0)-1 := by
        by_cases hi:w.val i=1
        · norm_num [e,finTwoEquiv,hi]
        · simp [e,finTwoEquiv,hi]
      simp_rw [hterm,sum_sub_distrib,← mul_sum,sum_boole]
      simp
    rw [hs,abs_le] at h
    have hk' : (Vale.WindowLower.occ w.val (1:Fin 2):ℝ)≤k := by exact_mod_cast (mem_filter.mp w.prop).2
    dsimp [A] at hkhi
    linarith [h.1]
  have hcard : Low.card≤Goodᶜ.card := by
    have h := Fintype.card_le_of_injective (fun w:Low=>⟨e w.val,hbad w⟩:Low→↥(Goodᶜ))
      (fun u v huv=>Subtype.ext (e.injective (congrArg Subtype.val huv)))
    simpa only [Fintype.card_coe] using h
  have h' : c'≤(Low.card:ℝ)/(2:ℝ)^n := by
    simpa [Vale.WindowLower.marginalLow,Vale.WindowLower.avg,sum_boole,Low] using hprob
  have hNtotal : (Good.card:ℝ)+(Goodᶜ.card:ℝ)=(2:ℝ)^n := by exact_mod_cast (by simpa using card_add_card_compl Good)
  change (Good.card:ℝ)/(2:ℝ)^n≤_
  have hden : 0<(2:ℝ)^n := by positivity
  have h'' := (le_div_iff₀ hden).mp h'
  have hcard' : (Low.card:ℝ)≤Goodᶜ.card := by exact_mod_cast hcard
  apply (div_le_iff₀ hden).mpr
  nlinarith
end
end Vale.CompanionSmall
