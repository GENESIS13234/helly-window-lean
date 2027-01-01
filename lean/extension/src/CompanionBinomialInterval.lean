import CompanionBinomialLower

/-! Uniform lower binomial tail at the integer budget by short-interval
tilting. Independent of the mean size; the loss is order sqrt(1+B). -/
namespace Vale.CompanionLarge
open Finset
open scoped BigOperators

theorem marginalLow_eq_binMass_sum {N r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ N)
    (c : Fin r) :
    Vale.WindowLower.marginalLow N k c = ∑ j ∈ Finset.Iic k, binMass N j (1/(r:ℝ)) := by
  classical
  let B (j : ℕ) := (univ : Finset (Fin N → Fin r)).filter
    (fun w => Vale.WindowLower.occ w c = j)
  have eq : ((univ : Finset (Fin N → Fin r)).filter (fun w => Vale.WindowLower.occ w c ≤ k)) =
      (Finset.Iic k).biUnion B := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,Finset.mem_Iic,B]
    constructor
    · intro H
      exact ⟨Vale.WindowLower.occ w c,H,rfl⟩
    · rintro ⟨j,jk,eq⟩
      exact eq.symm ▸ jk
  have dis : (↑(Iic k : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro w wi wj
    exact ne ((mem_filter.mp wi).2.symm.trans (mem_filter.mp wj).2)
  simp only [Vale.WindowLower.marginalLow,Vale.WindowLower.avg,sum_boole]
  rw [eq,card_biUnion dis,Nat.cast_sum]
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  have hjN := (mem_Iic.mp hj).trans hk
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  dsimp only [B]
  rw [Vale.WindowLower.exactHitsCard]
  push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
  unfold binMass
  rw [one_sub_div rp.ne']
  simp only [div_pow,one_pow]
  have split : (r:ℝ)^N = (r:ℝ)^j*(r:ℝ)^(N-j) := by
    rw [←pow_add,Nat.add_sub_of_le hjN]
  conv_lhs => rw [split]
  field_simp

private theorem tilt_mass_ratio {N k z : ℕ} (hk : 0 < k) (hkN : k < N) (hz : z ≤ N)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let q := (k:ℝ)/N
    binMass N z p = binMass N z q *
      Real.exp (-(N:ℝ)*bernoulliKL q p - ((k:ℝ)-z)*Real.log (p*(1-q)/(q*(1-p)))) := by
  let q := (k:ℝ)/N
  have np : 0 < (N:ℝ) := by exact_mod_cast (hk.trans hkN)
  have qp : 0 < q := div_pos (by exact_mod_cast hk) np
  have q1 : q < 1 := (div_lt_iff₀ np).mpr (by simpa using (show (k:ℝ)<N by exact_mod_cast hkN))
  have L := binomial_tilt_log hk hkN hz hp hp1
  dsimp only at L
  change Real.log (binMass N z p) - Real.log (binMass N z q) = _ at L
  rw [sub_eq_iff_eq_add] at L
  rw [← Real.exp_log (binMass_pos hz hp hp1),L,Real.exp_add,
      Real.exp_log (binMass_pos hz qp q1),mul_comm]

/-- Uniform lower binomial tail at integer k (0<k≤Np≤N/2).
The KL cost B is exact, and the prefactor is independent of N and p.
The interval is half the manuscript width to avoid an endpoint special
case, which changes only the absolute constant. -/
theorem bin_mass_lower_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ N k : ℕ, 0 < k → 0 < N →
      ∀ p : ℝ, (k:ℝ)/N ≤ p → p ≤ 1/2 →
        let B := (N:ℝ)*bernoulliKL ((k:ℝ)/N) p
        c/Real.sqrt (1+B) * Real.exp (-B) ≤
          ∑ z ∈ Iic k, binMass N z p := by
  obtain ⟨c,cp,H⟩ := bin_mass_point_lower
  refine ⟨c/2*Real.exp (-6),by positivity,?_⟩
  intro N k hk hN p kmean p2
  let q := (k:ℝ)/N
  let B := (N:ℝ)*bernoulliKL q p
  let D := Real.sqrt ((k:ℝ)/(1+B))
  let M := ⌊D/2⌋₊ + 1
  change (c/2*Real.exp (-6))/Real.sqrt (1+B) * Real.exp (-B) ≤ _
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have qp : 0 < q := div_pos kp np
  have pp : 0 < p := qp.trans_le kmean
  have p1 : p < 1 := by linarith
  have q2 : q ≤ 1/2 := kmean.trans p2
  have q1 : q < 1 := kmean.trans_lt p1
  have hkN : k < N := by
    have := (div_lt_iff₀ np).mp q1
    exact_mod_cast (by simpa using this : (k:ℝ)<N)
  have Bnon : 0 ≤ B := mul_nonneg np.le
    ((mul_nonneg pp.le (sq_nonneg _)).trans (kl_ge_sqrt qp kmean p1))
  have Bp : 0 < 1+B := by linarith
  have Dp : 0 < D := Real.sqrt_pos.2 (div_pos kp Bp)
  have Dsq : D^2 = (k:ℝ)/(1+B) := Real.sq_sqrt (div_nonneg kp.le Bp.le)
  have Dsqk : D^2 ≤ k := by rw [Dsq]; apply div_le_self kp.le; linarith
  have Dk : D ≤ k := by
    nlinarith only [Dsqk,k1,mul_nonneg kp.le (sub_nonneg.mpr k1),Dp.le]
  have Mpos : 0 < M := by dsimp [M]; omega
  have Mreal (v : ℕ) (hv : v ∈ Finset.range M) : (v:ℝ) ≤ D/2 := by
    have h : v ≤ ⌊D/2⌋₊ := by simpa [M,Nat.lt_succ_iff] using mem_range.mp hv
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have Dbound : D/2 ≤ (M:ℝ) := by dsimp [M]; push_cast; exact (Nat.lt_floor_add_one (D/2)).le
  have pt (v : ℕ) (hv : v ∈ range M) :
      c/Real.sqrt (k:ℝ) * Real.exp (-B-6) ≤ binMass N (k-v) p := by
    have vv := Mreal v hv
    have vk : v < k := by exact_mod_cast (by linarith [Dk] : (v:ℝ)<k)
    have zpos : 0 < k-v := Nat.sub_pos_of_lt vk
    have zN : k-v < N := (Nat.sub_le k v).trans_lt hkN
    let z := k-v
    have zcast : (z:ℝ) = (k:ℝ)-v := by dsimp [z]; rw [Nat.cast_sub vk.le]
    have zq : 0 < (z:ℝ)/N := by positivity
    have zq1 : (z:ℝ)/N ≤ 1 := (div_le_iff₀ np).mpr (by simpa using (show (z:ℝ)≤N by exact_mod_cast zN.le))
    have vnon : 0 ≤ (v:ℝ) := Nat.cast_nonneg v
    have v2 : (v:ℝ)^2 ≤ (k:ℝ)/(1+B) := by
      rw [←Dsq]
      apply pow_le_pow_left₀ vnon
      linarith
    have v2k : (v:ℝ)^2 ≤ k := by rw [←Dsq] at v2; exact v2.trans Dsqk
    have btilt : (N:ℝ)*bernoulliKL ((z:ℝ)/N) q ≤ 2 := by
      have hchi := mul_le_mul_of_nonneg_left (bernoulliKL_le_chisq zq.le zq1 qp q1) np.le
      have eq : (N:ℝ)*(((z:ℝ)/N-q)^2/(q*(1-q))) = (v:ℝ)^2/((k:ℝ)*(1-q)) := by
        rw [zcast]
        have Nq : (N:ℝ)*q = k := by dsimp [q]; field_simp
        have sub : ((k:ℝ)-(v:ℝ))/N-q = -(v:ℝ)/N := by dsimp [q]; ring
        rw [sub]
        have hdiv : 1-(k:ℝ)/N ≠ 0 := (sub_pos.2 q1).ne'
        dsimp [q]
        field_simp [np.ne',kp.ne',hdiv]
        <;> ring
      rw [eq] at hchi
      apply hchi.trans
      apply (div_le_iff₀ (mul_pos kp (sub_pos.2 q1))).mpr
      nlinarith only [v2k,mul_nonneg kp.le (show 0 ≤ (1/2:ℝ)-q by linarith)]
    have massq := H N z zpos zN q qp q1
    have mz : c/Real.sqrt (k:ℝ) * Real.exp (-2) ≤ binMass N z q := by
      refine (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)).trans massq
      · apply div_le_div_of_nonneg_left cp.le (Real.sqrt_pos.2 (by positivity))
        exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le k v))
      · exact Real.exp_le_exp.mpr (by linarith)
    let L := Real.log (p*(1-q)/(q*(1-p)))
    have cost : (v:ℝ)*L ≤ 4 := tilt_window_cost hk kmean p2 hN vnon v2
    have ratio := tilt_mass_ratio hk hkN zN.le pp p1
    dsimp only at ratio
    rw [neg_mul] at ratio
    change binMass N z p = binMass N z q * Real.exp (-B - ((k:ℝ)-(z:ℝ))*L) at ratio
    rw [zcast,show (k:ℝ)-((k:ℝ)-v)=v by ring] at ratio
    change _ ≤ binMass N z p
    rw [ratio,show -B-6 = -2+(-B-4) by ring,Real.exp_add,←mul_assoc]
    exact mul_le_mul mz (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (binMass_pos zN.le qp q1).le
  let I := (range M).image (fun v => k-v)
  have Iincl : I ⊆ Iic k := by
    rintro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_Iic.mpr (Nat.sub_le k v)
  have Icard : I.card = M := by
    rw [card_image_of_injOn]
    · simp
    · intro v hv w hw eq
      have vlt : v < k := by exact_mod_cast (by linarith [Mreal v hv,Dk] : (v:ℝ)<k)
      have wlt : w < k := by exact_mod_cast (by linarith [Mreal w hw,Dk] : (w:ℝ)<k)
      change k-v = k-w at eq
      omega
  have sumlb : (M:ℝ)*(c/Real.sqrt (k:ℝ)*Real.exp (-B-6)) ≤
      ∑ z ∈ I, binMass N z p := by
    have H := sum_le_sum (s := I) (f:=fun _=>c/Real.sqrt (k:ℝ)*Real.exp (-B-6))
      (g:=fun z=>binMass N z p) (fun z hz => by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact pt v hv)
    simpa [Icard,nsmul_eq_mul] using H
  have factor : (D/2)*(c/Real.sqrt (k:ℝ)*Real.exp (-B-6)) =
      (c/2*Real.exp (-6))/Real.sqrt (1+B)*Real.exp (-B) := by
    dsimp [D]
    rw [Real.sqrt_div kp.le,show -B-6 = -6+(-B) by ring,Real.exp_add]
    field_simp [Real.sqrt_ne_zero'.mpr kp,Real.sqrt_ne_zero'.mpr Bp]
    <;> ring
  rw [←factor]
  refine ((mul_le_mul_of_nonneg_right Dbound (by positivity)).trans sumlb).trans ?_
  exact sum_le_sum_of_subset_of_nonneg Iincl (fun z hz _ => (binMass_pos ((mem_Iic.mp hz).trans hkN.le) pp p1).le)

end Vale.CompanionLarge
