import CompanionUpperNumerics
import CompanionTailRestriction
import CompanionClip

/-! Entire large-deviation upper direction, conditional on a single
uniform one-colour score tail. All other geometry/probability/tree
interfaces are discharged by the exact existing lemmas and the given
uniform polynomial growth. The family-tail premise is precisely the one
remaining local statistical theorem, not the desired global conclusion. -/
namespace Vale.CompanionLarge
open Finset Vale.WindowLog Vale.CompanionUpper Vale.WindowUpper Vale.CompanionPacking

noncomputable def growingLambda (n r t : ℕ) : ℝ :=
  if t=0 then Real.log (Vale.Companion.Q n r t)
  else min (Real.log (((n:ℝ)-t)/(((r:ℝ)-1)*t))) (Real.log (Vale.Companion.Q n r t))

def UniformGrowingTail (C : ℝ) (v : ℕ) (K : ℝ) (k : ℕ) : Prop :=
  ∀ n r t : ℕ, 0 < n → 2 ≤ r → (t:ℝ) ≤ Vale.Companion.mean n r →
    2 ≤ Vale.Companion.rate n r t →
    ∀ u : ℝ, 0 ≤ u → u ≤ Vale.Companion.rate n r t →
      FamilyScoreTail C v (Vale.Companion.mean n r) (growingLambda n r t) u
        (K*(Vale.Companion.Q n r t)^k*Real.exp (-u))

theorem finiteHelly_upper_from_uniform_family
    (h : ℕ) (hh : 0 < h) (C K : ℝ) (v k : ℕ)
    (hC : 0 ≤ C) (hv : 0 < v) (hK : 1 ≤ K)
    (growth : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ n : ℕ, ∀ P : Fin n → ↥E, PolynomialGrowth (unionTraces P h) C v)
    (A₀ : ℝ) (hA : 0 < A₀)
    (split : ∀ {n : ℕ} (F : Finset (Finset (Fin n))),
      PolynomialGrowth F C v → ∀ m : ℝ, 0 < m → ∀ b : ℕ, 0 < b →
      UniformSplitNoise F m (A₀*Real.sqrt m) b)
    (uniform : UniformGrowingTail C v K k) :
    ∃ U J₀ : ℝ, 0 < U ∧ 0 < J₀ ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (E : Set V), E.Nonempty → RestrictedHelly E h →
      ∀ n r t : ℕ, 1 ≤ n → 2 ≤ r → (t:ℝ) ≤ Vale.Companion.mean n r →
      J₀ ≤ Vale.Companion.rate n r t →
      let R := Vale.Companion.R h n r t
      let Q := Vale.Companion.Q n r t
      let p := Vale.windowWorst E r t n
      0 < p ∧ -Real.log p ≤ Real.rpow Q U * min R (R^h) := by
  classical
  obtain ⟨J₀,Jpos,params⟩ := rate_upper_parameters h k hh K A₀ hK hA.le
  let D := k+2
  let U := ((D*h+1:ℕ):ℝ)
  refine ⟨U,J₀,by positivity,Jpos,?_⟩
  intro V _ _ _ E ne hel n r t hn hr ht hJ
  let J := Vale.Companion.rate n r t
  let Q := Vale.Companion.Q n r t
  let m := Vale.Companion.mean n r
  let lam := growingLambda n r t
  let a := Q^D
  let x := Real.exp (J/(h:ℝ))
  let B := ⌊x/a⌋₊
  let g := (J-33)/(h:ℝ)
  let Ktail := Real.exp (32+(h:ℝ))*K^h*Q^(h*(k+1))
  let Klocal := K*Q^k*Real.exp (-(g-1))
  let R := Vale.Companion.R h n r t
  let p := Vale.windowWorst E r t n
  obtain ⟨hJ2,hJA,B2,BJ,Blo,Bhi,gu,gj,smallLocal,smallTail,final⟩ := params J hJ
  change 2≤J at hJ2
  change 160*A₀≤J at hJA
  change 2≤B at B2
  change J^4≤(B:ℝ) at BJ
  change (B:ℝ)≤x/a at Blo
  change x/a≤2*(B:ℝ) at Bhi
  change 0≤g-1 at gu
  change g-1≤J at gj
  change 2*(B:ℝ)*Klocal≤1/2 at smallLocal
  change Ktail*(1/a)^h≤1/2 at smallTail
  change max (2*Ktail) ((4*Real.log 2*a)*a^(h-1))≤Q^(D*h+1) at final
  have rn : 0 < r := by omega
  have np : 0 < n := by omega
  have Q1 : 1 ≤ Q := by change 1≤2+J; linarith
  have a1 : 1 ≤ a := one_le_pow₀ Q1
  have Kpos : 0 < K := zero_lt_one.trans_le hK
  have Ktailn : 0 ≤ Ktail := by positivity
  have Klocaln : 0 ≤ Klocal := by positivity
  have Jm : J≤2*m := by
    have H := rate_upper_mean (Nat.cast_pos.mpr np) (by exact_mod_cast hr) (Nat.cast_nonneg t) ht
    change (n:ℝ)*bernoulliKL ((t:ℝ)/n) (1/(r:ℝ))≤2*m at H
    rw [← rate_bernoulliKL np hr] at H
    exact H
  have mp : 0 < m := by linarith
  have clip := natural_rate_clipping np hr ht hJ2
  change 0≤lam ∧ lam≤Real.log Q ∧ J-32≤eta (r:ℝ) lam*m-lam*t ∧
    eta (r:ℝ) lam*m-lam*t≤J at clip
  have hg : 0 ≤ g := by linarith
  have hgeq : (h:ℝ)*g=J-33 := by dsimp [g]; field_simp [Nat.cast_ne_zero.mpr hh.ne']
  have gap : (h:ℝ)*g<eta (r:ℝ) lam*m-lam*t := by linarith only [hgeq,clip.2.2.1]
  have J32 : 32<J := by
    have H := mul_nonneg (Nat.cast_nonneg h) hg
    linarith [hgeq]
  have lamp : 0 < lam := by
    by_contra! H
    have e : lam=0 := le_antisymm H clip.1
    have contradiction := clip.2.2.1
    rw [e] at contradiction
    simp [eta] at contradiction
    linarith
  have he : 0 ≤ eta (r:ℝ) lam := (eta_bounds (by exact_mod_cast hr) lamp.le).1
  have size0 := natural_clipped_size_bounds (b:=(r:ℝ)) np hr (by exact_mod_cast hr) ht hJ2
  have etaSize : eta (r:ℝ) lam*Real.sqrt m≤8*Real.sqrt J := size0.1
  obtain ⟨size,drift⟩ := tree_rate_sizing hJ2 Jm hA.le hJA BJ he etaSize
  obtain ⟨P,eqP⟩ := (Vale.windowWorst_spec E ne r t n rn).1
  let F := unionTraces P h
  have full : univ∈F := full_mem_unionTraces P hh
  have grow : PolynomialGrowth F C v := growth V E ne hel n P
  have rootTail (c : Fin r) (u : ℝ) (hu : 0≤u) (huj : u≤J) :
      avg (fun w : Fin n→Fin r => if ∃ H∈F,u≤score H c w lam then (1:ℝ) else 0)
          ≤ (K*Q^k)*Real.exp (-u) := by
    exact uniform n r t np hr ht hJ2 u hu huj n r hr F full grow
      (by change m/2≤m; linarith)
      (by change m≤2*m; linarith) c
  have Kroot : 1≤K*Q^k := by
    calc
      (1:ℝ) = 1*1 := by norm_num
      _ ≤ K*Q^k := mul_le_mul hK (one_le_pow₀ Q1) (by norm_num) Kpos.le
  have failed := finiteHelly_failureFromScoreTail E hel P rn lam J (K*Q^k)
    lamp.le he (by linarith) Kroot clip.2.2.1 rootTail
  have polynomial := grouped_failure_poly (k:=k) hh rn (show 0≤J by linarith) Kpos.le
  have rEq : (r:ℝ)/x = R := by dsimp [x,R,Vale.Companion.R,J]; rw [neg_div,Real.exp_neg]; ring
  have tail : 1-p ≤ Ktail*((r:ℝ)/x)^h := by
    rw [rEq]
    change 1-Vale.windowWorst E r t n ≤ _
    rw [eqP]
    exact failed.trans polynomial
  have block (hBr : B≤r) : 0<p ∧ -Real.log p≤(2*Real.log 2)*(r:ℝ)/B := by
    have noise := split F grow m mp B (by omega)
    have locTail := uniform n r t np hr ht hJ2 (g-1) gu gj
    have local' : FamilyScoreTail C v m lam (g-1) Klocal := locTail
    have localBlock := block_tail_from_family (r:=r) B2 full grow local'
    have H := finiteHelly_rareFromLocal E hel P hh B2 hBr m (A₀*Real.sqrt m) lam g 1 Klocal
      mp (by positivity) rfl lamp hg zero_le_one Klocaln gap size (by simpa using drift)
      smallLocal noise localBlock
    dsimp only at H
    rw [actual_success E t P rn, ← eqP, sub_sub_cancel] at H
    exact H
  obtain ⟨pos,bd⟩ := floor_crossover (b:=B) (r:=r) (h:=h) hh rn (by omega)
    (x:=x) (A:=a) (K:=Ktail) (L:=2*Real.log 2) (p:=p) (Real.exp_pos _) a1 Ktailn
    (show 0≤2*Real.log 2 by positivity) Blo Bhi smallTail tail block
  refine ⟨pos,?_⟩
  rw [rEq] at bd
  have minnon : 0≤min R (R^h) := by
    have Rpos : 0≤R := by dsimp [R,Vale.Companion.R]; positivity
    exact le_min Rpos (pow_nonneg Rpos _)
  have coeff : max (2*Ktail) ((2*(2*Real.log 2)*a)*a^(h-1)) ≤ Q^(D*h+1) := by
    simpa [show (2:ℝ)*(2*Real.log 2)=4*Real.log 2 by ring] using final
  have H := bd.trans (mul_le_mul_of_nonneg_right coeff minnon)
  change -Real.log p≤Real.rpow Q U * min R (R^h)
  have e : Real.rpow Q U = Q^(D*h+1) := Real.rpow_natCast Q (D*h+1)
  rwa [e]

end Vale.CompanionLarge
