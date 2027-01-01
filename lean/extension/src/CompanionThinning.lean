import CompanionThinningSwap
import CompanionConcentration
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators
noncomputable def fullSupK (C : ℝ) (v : ℕ) : ℝ :=
  max 1 ((C*(4*(v:ℝ)+3)^v)^2)
noncomputable def fullSupB (C : ℝ) (v : ℕ) (u : ℝ) : ℝ :=
  u+2*Real.log (fullSupK C v)+2*(2*(v:ℝ)*Real.log 16)+1
noncomputable def fullSupBound (C : ℝ) (v : ℕ) (u M : ℝ) : ℝ :=
  2*Real.sqrt (4*M*fullSupB C v u)+Real.sqrt (2*M*(u+Real.log (fullSupK C v)))

theorem fullSupK_one (C : ℝ) (v : ℕ) : 1≤fullSupK C v := le_max_left _ _
theorem fullSupB_pos (C : ℝ) (v : ℕ) {u : ℝ} (hu : 0≤u) :
    0<fullSupB C v u := by
  have hlog := Real.log_nonneg (fullSupK_one C v)
  have hq : 0≤2*(v:ℝ)*Real.log 16 := by positivity
  unfold fullSupB; linarith

theorem fullSupBound_mono (C : ℝ) (v : ℕ) {u M N : ℝ}
    (hu : 0≤u) (hMN : M≤N) : fullSupBound C v u M ≤ fullSupBound C v u N := by
  have B0 := (fullSupB_pos C v hu).le
  have U0 := add_nonneg hu (Real.log_nonneg (fullSupK_one C v))
  unfold fullSupBound
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN (by norm_num)) B0
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN (by norm_num)) U0)

open Classical in
/-- The actual fair-bit supremum on an arbitrary support, transferred
from the verified full supremum with exactly preserved trace class. -/
theorem fair_restricted_supremum {n : ℕ} (A : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (C u : ℝ) (v : ℕ)
    (hv : 0<v) (hC : 0≤C) (hu : 0≤u) (growth : PolynomialGrowth F C v) :
    onPilotAvg (fun f : ↥A → Fin 2 =>
      if ∃ H∈F, fullSupBound C v u A.card <
        |(pilotHits A H f (by norm_num):ℝ)-(pilotTrace A H).card/2|
      then (1:ℝ) else 0) ≤ 4*Real.exp (-u) := by
  by_cases hA : A.card=0
  · have eA : A=∅ := card_eq_zero.mp hA
    subst A
    have H0 (H : Finset (Fin n)) (f : ↥(∅ : Finset (Fin n))→Fin 2) :
        pilotHits ∅ H f (by norm_num)=0 ∧ (pilotTrace ∅ H).card=0 := by
      have eq : pilotTrace (∅ : Finset (Fin n)) H=∅ := card_eq_zero.mp (by rw [pilotTrace_card]; simp)
      simp [pilotHits,eq]
    have eq (f : ↥(∅ : Finset (Fin n))→Fin 2) :
        ¬ ∃ H∈F, fullSupBound C v u (∅ : Finset (Fin n)).card <
          |(pilotHits ∅ H f (by norm_num):ℝ)-(pilotTrace ∅ H).card/2| := by
      rintro ⟨H,hH,hbad⟩
      obtain ⟨h1,h2⟩ := H0 H f
      simp [h1,h2,fullSupBound] at hbad
    calc
      _ ≤ onPilotAvg (A := (∅ : Finset (Fin n))) (fun _f : ↥(∅ : Finset (Fin n))→Fin 2 => (0:ℝ)) := by
        apply onPilotAvg_mono; intro f; rw [if_neg (eq f)]
      _ = 0 := by simp [onPilotAvg]
      _ ≤ _ := by positivity
  · have Ap : 0<A.card := Nat.pos_of_ne_zero hA
    let e : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
    let W := e.arrowCongr (Equiv.refl (Fin 2))
    let G := restrictedTraces A F e
    have gr := restrictedGrowth A F e C v growth
    obtain ⟨bad,bound,good⟩ := polynomial_trace_full_supremum Ap (by norm_num : 0<2)
      G C u v hv hC hu gr (0:Fin 2)
    let B (f : ↥A → Fin 2) : ℝ := if W f∈bad then 1 else 0
    have pt (f : ↥A → Fin 2) :
        (if ∃ H∈F, fullSupBound C v u A.card <
          |(pilotHits A H f (by norm_num):ℝ)-(pilotTrace A H).card/2| then (1:ℝ) else 0)
          ≤ B f := by
      by_cases hf : W f∈bad
      · simp only [B,hf,ite_true]
        split_ifs <;> norm_num
      · simp only [B,hf,ite_false]
        by_contra! Hbad
        split_ifs at Hbad with HH
        · obtain ⟨H,hH,hbad⟩ := HH
          let T := (pilotTrace A H).map e.toEmbedding
          have memT : T∈G := mem_image_of_mem _ hH
          have ce := good (W f) hf T memT
          have eq : centeredCount T (0:Fin 2) (W f) =
              (pilotHits A H f (by norm_num):ℝ)-(pilotTrace A H).card/2 := by
            unfold centeredCount pilotHits hits
            rw [card_map,filter_map,card_map]
            simp [W,Function.comp_def,Equiv.arrowCongr_apply]
          rw [eq] at ce
          exact (not_lt_of_ge ce) hbad
        · linarith
    apply (onPilotAvg_mono pt).trans
    unfold onPilotAvg B
    have eq := Equiv.sum_comp W (fun w => if w∈bad then (1:ℝ) else 0)
    change (∑ f : ↥A → Fin 2, if W f∈bad then (1:ℝ) else 0) = _ at eq
    rw [eq]
    exact (avg_indicator_mass bad).trans_le bound

open Classical in
/-- For fixed original pairs, the fair randomization bound depends on
the support size, not on the original number of labels. -/
theorem swapped_difference_bound {n b : ℕ} (k : ℕ) (p : Fin n → Fin b×Fin b)
    (F : Finset (Finset (Fin n))) (C u : ℝ) (v : ℕ)
    (hv : 0<v) (hC : 0≤C) (hu : 0≤u) (growth : PolynomialGrowth F C v)
    (M : ℝ) (supportBound : ((disagreementSupport k p).card:ℝ)≤M) :
    avg (fun e : Fin n→Fin 2 =>
      if differenceBad F k (2*fullSupBound C v u M) (swapPairWord e p) then (1:ℝ) else 0)
      ≤ 4*Real.exp (-u) := by
  let A := disagreementSupport k p
  let I (f : ↥A → Fin 2) : ℝ :=
    if ∃ H∈F, fullSupBound C v u A.card <
      |(pilotHits A H f (by norm_num):ℝ)-(pilotTrace A H).card/2|
    then 1 else 0
  have pt (e : Fin n→Fin 2) :
      (if differenceBad F k (2*fullSupBound C v u M) (swapPairWord e p) then (1:ℝ) else 0)
      ≤ I (fun j => alignedFlipWord k p e j.val) := by
    by_cases he : differenceBad F k (2*fullSupBound C v u M) (swapPairWord e p)
    · have he0 := he
      obtain ⟨H,hH,hbad⟩ := he
      have hs := pairedDifference_swap_eq k p e H
      change pairedDifference H k (swapPairWord e p) =
        2*((pilotHits A H (fun j => alignedFlipWord k p e j.val) (by norm_num):ℝ)-(pilotTrace A H).card/2) at hs
      rw [hs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hbad
      have bound := fullSupBound_mono C v hu supportBound
      have ex : ∃ H∈F, fullSupBound C v u A.card <
          |(pilotHits A H (fun j => alignedFlipWord k p e j.val) (by norm_num):ℝ)-(pilotTrace A H).card/2| :=
        ⟨H,hH,by linarith⟩
      simp [he0,I,ex]
    · simp [he,I]; split_ifs <;> norm_num
  apply (thin_avg_mono pt).trans
  rw [show (avg fun e : Fin n → Fin 2 => I (fun j => alignedFlipWord k p e j.val)) =
    avg (fun e => (fun w : Fin n → Fin 2 => I (fun j=>w j.val)) (alignedFlipWord k p e)) from rfl,
    avg_align k p (fun w : Fin n→Fin 2 => I (fun j=>w j.val)),avg_restrict_word A (by norm_num)]
  exact fair_restricted_supremum A F C u v hv hC hu growth

open Classical in
/-- Sparse uniform concentration: exact independent-copy
symmetrization recovers the effective sample size V=nk/b. -/
theorem sparse_thinning_supremum {n b k : ℕ} (bp : 0<b) (hk : k≤b)
    (F : Finset (Finset (Fin n))) (C u : ℝ) (v : ℕ)
    (hv : 0<v) (hC : 0≤C) (hu : 1≤u) (growth : PolynomialGrowth F C v)
    (Vlarge : u≤(n:ℝ)*(k:ℝ)/b) :
    let V := (n:ℝ)*(k:ℝ)/b
    avg (fun w : Fin n→Fin b =>
      if thinningBad F k (4*fullSupBound C v u (8*V)) w then (1:ℝ) else 0) ≤
      10*Real.exp (-u) := by
  let V := (n:ℝ)*(k:ℝ)/b
  let L := 2*fullSupBound C v u (8*V)
  have Vp : 0<V := by dsimp [V]; linarith
  have Bge : 1≤fullSupB C v u := by
    unfold fullSupB
    have hlog := Real.log_nonneg (fullSupK_one C v)
    have hq : 0≤2*(v:ℝ)*Real.log 16 := by positivity
    linarith
  have Lge : Real.sqrt (2*V) ≤ L := by
    have H := Real.sqrt_le_sqrt (show 2*V≤4*(8*V)*fullSupB C v u from by nlinarith)
    unfold L fullSupBound
    linarith only [H,Real.sqrt_nonneg (4*(8*V)*fullSupB C v u),Real.sqrt_nonneg (2*(8*V)*(u+Real.log (fullSupK C v)))]
  have Lp : 0<L := (Real.sqrt_pos.2 (by positivity : 0<2*V)).trans_le Lge
  have LV : 2*V≤L^2 := by
    have H := (sq_le_sq₀ (Real.sqrt_nonneg (2*V)) Lp.le).2 Lge
    rwa [Real.sq_sqrt (by positivity : 0≤2*V)] at H
  have sym := thinning_symmetrize bp hk F L Lp LV
  have diff : pairedAvg (fun p : Fin n→Fin b×Fin b =>
      if differenceBad F k L p then (1:ℝ) else 0) ≤
      Real.exp (-2*V)+4*Real.exp (-u) := by
    rw [pairedAvg_random_swap]
    have pt (p : Fin n→Fin b×Fin b) :
        avg (fun e : Fin n→Fin 2 => if differenceBad F k L (swapPairWord e p) then (1:ℝ) else 0)
        ≤ (if 8*V < (disagreementSupport k p).card then 1 else 0)+4*Real.exp (-u) := by
      by_cases h : 8*V < (disagreementSupport k p).card
      · have bound1 : avg (fun e : Fin n→Fin 2 => if differenceBad F k L (swapPairWord e p) then (1:ℝ) else 0)≤1 := by
          calc
            _ ≤ avg (fun _e : Fin n→Fin 2 => (1:ℝ)) := by
              apply thin_avg_mono
              intro e; split_ifs <;> norm_num
            _ = 1 := thin_avg_const (by norm_num) _
        simp [h]; linarith [Real.exp_pos (-u)]
      · simp only [h,ite_false,zero_add]
        exact swapped_difference_bound k p F C u v hv hC (by linarith) growth (8*V) (le_of_not_gt h)
    apply (pairedAvg_mono pt).trans
    rw [pairedAvg_add,pairedAvg_const bp]
    exact add_le_add_left (disagreement_support_tail (n:=n) bp hk) _
  have expB : Real.exp (-2*V)≤Real.exp (-u) := Real.exp_le_exp.mpr (by dsimp [V]; linarith)
  have result := sym.trans (mul_le_mul_of_nonneg_left diff (by norm_num))
  change avg (fun w : Fin n→Fin b => if thinningBad F k (4*fullSupBound C v u (8*V)) w then (1:ℝ) else 0) ≤ _
  simpa [L,show (2:ℝ)*(2*fullSupBound C v u (8*V))=4*fullSupBound C v u (8*V) by ring] using
    result.trans (by linarith)

noncomputable def thinConstant (C : ℝ) (v : ℕ) : ℝ :=
  8*Real.sqrt (32*(2+2*Real.log (fullSupK C v)+2*(2*(v:ℝ)*Real.log 16)))+
  4*Real.sqrt (16*(1+Real.log (fullSupK C v)))

theorem thinConstant_nonneg (C : ℝ) (v : ℕ) : 0≤thinConstant C v := by
  unfold thinConstant; positivity

/-- Explicit growth-dependent constant for sparse sampling. It is
independent of the number of labels and of their retention rate. -/
theorem thin_bound_size (C : ℝ) (v : ℕ) {u V : ℝ} (hu : 1≤u) (hV : 0≤V) :
    4*fullSupBound C v u (8*V) ≤ thinConstant C v*Real.sqrt (V*u) := by
  let a := Real.log (fullSupK C v)
  let q := 2*(v:ℝ)*Real.log 16
  have a0 : 0≤a := Real.log_nonneg (fullSupK_one C v)
  have q0 : 0≤q := by dsimp [q]; positivity
  have u0 : 0≤u := by linarith
  have hB : fullSupB C v u ≤ u*(2+2*a+2*q) := by
    change u+2*a+2*q+1≤_
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu) a0,mul_nonneg (sub_nonneg.mpr hu) q0]
  have ht : u+a≤u*(1+a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) a0]
  have H1 : Real.sqrt (4*(8*V)*fullSupB C v u) ≤
      Real.sqrt (32*(2+2*a+2*q))*Real.sqrt (V*u) := by
    rw [← Real.sqrt_mul (by positivity : 0≤32*(2+2*a+2*q))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 4*(8*V)*(u*(2+2*a+2*q)) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have H2 : Real.sqrt (2*(8*V)*(u+a)) ≤ Real.sqrt (16*(1+a))*Real.sqrt (V*u) := by
    rw [← Real.sqrt_mul (by positivity : 0≤16*(1+a))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2*(8*V)*(u*(1+a)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  change 4*(2*Real.sqrt (4*(8*V)*fullSupB C v u)+Real.sqrt (2*(8*V)*(u+a))) ≤
    (8*Real.sqrt (32*(2+2*a+2*q))+4*Real.sqrt (16*(1+a)))*Real.sqrt (V*u)
  linarith only [H1,H2]

open Classical in
theorem sparse_thinning_sqrt_bound {n b k : ℕ} (bp : 0<b) (hk : k≤b)
    (F : Finset (Finset (Fin n))) (C u : ℝ) (v : ℕ)
    (hv : 0<v) (hC : 0≤C) (hu : 1≤u) (growth : PolynomialGrowth F C v)
    (Vlarge : u≤(n:ℝ)*(k:ℝ)/b) :
    let V := (n:ℝ)*(k:ℝ)/b
    avg (fun w : Fin n→Fin b =>
      if thinningBad F k (thinConstant C v*Real.sqrt (V*u)) w then (1:ℝ) else 0) ≤
      10*Real.exp (-u) := by
  dsimp only
  apply le_trans _ (sparse_thinning_supremum bp hk F C u v hv hC hu growth Vlarge)
  apply thin_avg_mono
  intro w
  by_cases H : thinningBad F k (thinConstant C v*Real.sqrt ((n:ℝ)*(k:ℝ)/b*u)) w
  · have H0 := H
    obtain ⟨A,hA,hviol⟩ := H
    have hbound := thin_bound_size C v hu (show 0≤(n:ℝ)*(k:ℝ)/b by positivity)
    have H' : thinningBad F k (4*fullSupBound C v u (8*((n:ℝ)*(k:ℝ)/b))) w :=
      ⟨A,hA,hbound.trans_lt hviol⟩
    simp [H0,H']
  · simp [H]; split_ifs <;> norm_num
end Vale.CompanionUpper
