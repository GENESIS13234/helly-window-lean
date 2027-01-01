import CompanionThinning
import CompanionNear
namespace Vale.CompanionUpper
open Finset Vale.CompanionLarge Vale.WindowUpper Vale.CompanionPacking
open scoped BigOperators

theorem pilot_selectedCount {n b : ℕ} (H : Finset (Fin n)) (h : ℕ) (w : Fin n→Fin b) :
    selectedCount H h w = (pilotSet h w∩H).card := by
  unfold selectedCount
  congr 1
  ext j
  simp [pilotSet,and_comm]

theorem selectedCentered_pilot {n b : ℕ} (H : Finset (Fin n)) (h : ℕ) (w : Fin n→Fin b) :
    selectedCentered H h w =
      ((pilotSet h w∩H).card:ℝ)-((h:ℝ)/b)*(H.card:ℝ) := by
  rw [selectedCentered,pilot_selectedCount]

open Classical in
/-- The pilot weights of the accepted set are exactly the probabilities
of the corresponding events in the original word. -/
theorem pilotWeight_event {n b h : ℕ} (hb : h≤b) (bp : 0<b) (hp : 0<h)
    (good : Finset (Fin n)→Prop) :
    (∑ A : Finset (Fin n), if ¬good A then pilotWeight b h A else 0) =
      avg (fun w : Fin n→Fin b => if ¬good (pilotSet h w) then (1:ℝ) else 0) := by
  let G (A : Finset (Fin n)) (_ : ↥A→Fin h) : ℝ := if ¬good A then 1 else 0
  have eq : pilotAvg hb G =
      avg (fun w : Fin n→Fin b => if ¬good (pilotSet h w) then 1 else 0) := rfl
  rw [← eq,pilotAvg_mixture hb bp hp]
  change _ = ∑ A : Finset (Fin n), pilotWeight b h A*onPilotAvg (G A)
  apply sum_congr rfl
  intro A _
  by_cases ha : good A
  · simp [ha,G,onPilotAvg]
  · simp [ha,G,onPilotAvg_one A hp]

noncomputable def pilotSizeConstant (C : ℝ) (v : ℕ) : ℝ := 2*(1+thinConstant C v)
noncomputable def pilotCountError (C : ℝ) (v : ℕ) : ℝ := thinConstant C v*Real.sqrt 6

def pilotGood {n : ℕ} (F : Finset (Finset (Fin n))) (b h : ℕ) (C : ℝ) (v : ℕ)
    (m J : ℝ) (A : Finset (Fin n)) : Prop :=
    (A.card:ℝ) ≤ pilotSizeConstant C v*m*h ∧
    ∀ H∈F, ((h:ℝ)/b)*(H.card:ℝ)-((A∩H).card:ℝ) ≤
      pilotCountError C v * Real.sqrt (m*(h:ℝ)*J)

theorem pilotSizeConstant_pos (C : ℝ) (v : ℕ) : 0<pilotSizeConstant C v := by
  unfold pilotSizeConstant; linarith [thinConstant_nonneg C v]

theorem pilotCountError_nonneg (C : ℝ) (v : ℕ) : 0≤pilotCountError C v := by
  unfold pilotCountError
  exact mul_nonneg (thinConstant_nonneg C v) (Real.sqrt_nonneg _)

open Classical in
/-- Actual good-pilot event: in the sparse case it follows from the
effective-sample-size concentration just proved, and in the full pilot
case it is deterministic. -/
theorem pilot_good_probability {n b h : ℕ} (hb : h≤b) (hp : 2≤h)
    (F : Finset (Finset (Fin n))) (full : univ∈F)
    (C m J : ℝ) (v : ℕ) (hv : 0<v) (hC : 0≤C)
    (hJ : 2≤J) (Jm : J≤2*m)
    (low : m/2≤(n:ℝ)/b) (high : (n:ℝ)/b≤2*m)
    (hbig : h=b ∨ (2+J)^4≤(h:ℝ)) (growth : PolynomialGrowth F C v) :
    (∑ A : Finset (Fin n), if ¬pilotGood F b h C v m J A then pilotWeight b h A else 0)
        ≤ 10*Real.exp (-3*J) := by
  have bp : 0<b := by omega
  have br : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr (by omega)
  have mp : 0<m := by linarith
  have Jp : 0<J := by linarith
  let V := (n:ℝ)*(h:ℝ)/b
  let D := thinConstant C v
  have Dn : 0≤D := thinConstant_nonneg C v
  have Vlo : m*(h:ℝ)/2≤V := by
    have H := mul_le_mul_of_nonneg_right low hr.le
    dsimp [V]; linarith only [show m*(h:ℝ)/2=(m/2)*(h:ℝ) by ring,
      show (n:ℝ)*(h:ℝ)/b=((n:ℝ)/b)*(h:ℝ) by ring,H]
  have Vhi : V≤2*m*h := by
    have H := mul_le_mul_of_nonneg_right high hr.le
    dsimp [V]; convert H using 1 <;> ring
  rw [pilotWeight_event hb bp (by omega)]
  rcases hbig with he|hb4
  · have good (w : Fin n→Fin b) : pilotGood F b h C v m J (pilotSet h w) := by
      have Aeq : pilotSet h w=univ := by
        ext j; simp [pilotSet,he,(w j).isLt]
      unfold pilotGood
      rw [Aeq,card_univ,Fintype.card_fin]
      constructor
      · have hh : (h:ℝ)=(b:ℝ) := Nat.cast_inj.mpr he
        have H := (div_le_iff₀ br).1 high
        have B : 2*m*h≤pilotSizeConstant C v*m*h := by
          unfold pilotSizeConstant
          nlinarith [mul_nonneg (mul_nonneg Dn mp.le) hr.le]
        exact (by rw [← hh] at H; exact H.trans B)
      · intro H _
        rw [univ_inter,he]
        simp [br.ne',mul_nonneg (pilotCountError_nonneg C v) (Real.sqrt_nonneg _)]
    simp [good,avg]
    positivity
  · have h12 : (12:ℝ)≤h := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (show 4≤2+J by linarith) 4
      norm_num at H
      linarith
    have V3 : 3*J≤V := by
      have H := mul_le_mul_of_nonneg_right h12 mp.le
      linarith [Vlo]
    have sampling := sparse_thinning_sqrt_bound bp hb F C (3*J) v hv hC (by linarith) growth V3
    have point (w : Fin n→Fin b) :
        (if ¬pilotGood F b h C v m J (pilotSet h w) then (1:ℝ) else 0) ≤
        (if thinningBad F h (D*Real.sqrt (V*(3*J))) w then 1 else 0) := by
      by_cases bad : thinningBad F h (D*Real.sqrt (V*(3*J))) w
      · simp [bad]; split_ifs <;> norm_num
      · have all (H : Finset (Fin n)) (hH : H∈F) :
            |selectedCentered H h w| ≤ D*Real.sqrt (V*(3*J)) :=
          le_of_not_gt (fun hh => bad ⟨H,hH,hh⟩)
        have good : pilotGood F b h C v m J (pilotSet h w) := by
          constructor
          · have univB := (abs_le.mp (all univ full)).2
            rw [selectedCentered_pilot,inter_univ,card_univ,Fintype.card_fin] at univB
            have Vsqrt : Real.sqrt (V*(3*J))≤V := by
              have Vn : 0≤V := le_trans (by linarith) V3
              have H := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left V3 Vn)
              rwa [← pow_two,Real.sqrt_sq Vn] at H
            have H := mul_le_mul_of_nonneg_left Vsqrt Dn
            have nV : (h:ℝ)/b*n=V := by dsimp [V]; ring
            rw [nV] at univB
            have AB : ((pilotSet h w).card:ℝ) ≤ (1+D)*V := by nlinarith [univB,H]
            exact AB.trans (by unfold pilotSizeConstant; nlinarith only [mul_le_mul_of_nonneg_left Vhi (by linarith : 0≤1+D)])
          · intro H hH
            have Hb := (abs_le.mp (all H hH)).1
            rw [selectedCentered_pilot] at Hb
            have Sqrt : Real.sqrt (V*(3*J))≤Real.sqrt 6*Real.sqrt (m*(h:ℝ)*J) := by
              rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤6)]
              apply Real.sqrt_le_sqrt
              nlinarith only [mul_le_mul_of_nonneg_right Vhi (show 0≤3*J by linarith)]
            have Err := mul_le_mul_of_nonneg_left Sqrt Dn
            change _ ≤ D*Real.sqrt 6*Real.sqrt (m*(h:ℝ)*J)
            linarith only [Hb,Err]
        simp [bad,good]
    exact (thin_avg_mono point).trans (by simpa only [D,V,neg_mul] using sampling)

theorem abs_card_sub_le_separation {n : ℕ} (A B : Finset (Fin n)) :
    |(A.card:ℝ)-(B.card:ℝ)|≤(separation A B).card := by
  classical
  have sub1 : A⊆B∪separation A B := by
    intro j hj
    by_cases hb : j∈B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (by simp [separation,hj,hb])
  have sub2 : B⊆A∪separation A B := by
    intro j hj
    by_cases ha : j∈A
    · exact mem_union_left _ ha
    · exact mem_union_right _ (by simp [separation,ha,hj])
  have h1 : (A.card:ℝ)≤(B.card:ℝ)+(separation A B).card := by
    exact_mod_cast (card_le_card sub1).trans (card_union_le _ _)
  have h2 : (B.card:ℝ)≤(A.card:ℝ)+(separation A B).card := by
    exact_mod_cast (card_le_card sub2).trans (card_union_le _ _)
  rw [abs_le]; constructor <;> linarith

noncomputable def chainNetK (C δ : ℝ) (v : ℕ) : ℝ :=
  max 1 ((C*((4*(v:ℝ)+3)/δ)^v)^2)
noncomputable def chainNetB (C δ u : ℝ) (v : ℕ) : ℝ :=
  u+2*Real.log (chainNetK C δ v)+2*(2*(v:ℝ)*Real.log 16)+1
noncomputable def pilotChainError (h : ℕ) (C δ u lam M : ℝ) (v : ℕ) : ℝ :=
  lam*(2*Real.sqrt (4*δ*M*chainNetB C δ u v))+
    (lam-eta (h:ℝ) lam)*δ*M/h

open Classical in
/-- Actual conditional net and chain data on any given pilot. The
representatives are lifted back to original traces and retain their
distance and score estimates. -/
theorem pilot_chain_data {n h : ℕ} (hh : 2≤h)
    (F : Finset (Finset (Fin n))) (full : univ∈F)
    (A : Finset (Fin n)) (C δ u lam : ℝ) (v : ℕ)
    (hv : 0<v) (hC : 0≤C) (hd : 0<δ) (hd1 : δ≤1) (hu : 0≤u) (hl : 0≤lam)
    (growth : PolynomialGrowth F C v) :
    ∃ net : Finset (Finset (Fin n)), (net.card:ℝ)≤chainNetK C δ v ∧
      ∃ bad : (↥A→Fin h)→Prop,
      onPilotAvg (fun f=>if bad f then (1:ℝ) else 0)≤2*Real.exp (-u) ∧
      ∀ f, ¬bad f → ∀ H∈F, ∃ X∈net,
        pilotScore A H f (by omega) lam ≤ pilotScore A X f (by omega) lam+
          pilotChainError h C δ u lam A.card v := by
  have hp : 0<h := by omega
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  by_cases Aempty : A.card=0
  · have he := card_eq_zero.mp Aempty
    subst A
    refine ⟨{univ},by simp [chainNetK],fun _=>False,?_,?_⟩
    · simp [onPilotAvg]; positivity
    · intro f _ H _
      have eq (T : Finset (Fin n)) : pilotScore ∅ T f hp lam=0 := by
        have he : pilotTrace (∅ : Finset (Fin n)) T=∅ := card_eq_zero.mp (by rw [pilotTrace_card]; simp)
        simp [pilotScore,pilotHits,he]
      exact ⟨univ,by simp,by simp [eq,pilotChainError]⟩
  · have Ap : 0<A.card := Nat.pos_of_ne_zero Aempty
    let e : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
    let W := e.arrowCongr (Equiv.refl (Fin h))
    let G := restrictedTraces A F e
    have gr := restrictedGrowth A F e C v growth
    obtain ⟨T,tSub,tCard,bad,badmass,good⟩ := polynomial_trace_chaining_near Ap hp G C δ u v hv hC hd hd1 hu gr (⟨0,hp⟩:Fin h)
    have lift (X : ↥T) : ∃ H∈F, (pilotTrace A H).map e.toEmbedding=X.val :=
      mem_image.mp (tSub X.property)
    let lifted (X : ↥T) := (lift X).choose
    let net := univ.image lifted
    have netCount : (net.card:ℝ)≤chainNetK C δ v := by
      have H : net.card≤T.card := card_image_le.trans_eq (by simp)
      exact (Nat.cast_le.mpr H).trans tCard
    let badF (f : ↥A→Fin h) : Prop := W f∈bad
    refine ⟨net,netCount,badF,?_,?_⟩
    · let G' (w : Fin A.card→Fin h) : ℝ := if w∈bad then 1 else 0
      calc
        _ = (∑ f : ↥A→Fin h,G' (W f))/(h:ℝ)^A.card := by
          unfold onPilotAvg
          congr 1
          apply sum_congr rfl
          intro f _
          by_cases hb : W f∈bad <;> simp [G',badF,hb]
        _ = avg G' := by rw [Equiv.sum_comp W G']; rfl
        _ ≤ _ := (avg_indicator_mass bad).trans_le badmass
    · intro f hf H hH
      let HH := (pilotTrace A H).map e.toEmbedding
      have Hmem : HH∈G := mem_image_of_mem _ hH
      obtain ⟨X,hX,dist,cc⟩ := good (W f) hf HH Hmem
      let z : ↥T := ⟨X,hX⟩
      let P := lifted z
      have liftEq : (pilotTrace A P).map e.toEmbedding=X := (lift z).choose_spec.2
      refine ⟨P,mem_image_of_mem lifted (mem_univ z),?_⟩
      have count (Q : Finset (Fin n)) :
          centeredCount ((pilotTrace A Q).map e.toEmbedding) (⟨0,hp⟩:Fin h) (W f) =
            (pilotHits A Q f hp:ℝ)-(pilotTrace A Q).card/(h:ℝ) := by
        unfold centeredCount pilotHits hits
        rw [card_map,filter_map,card_map]
        simp [W,Function.comp_def,Equiv.arrowCongr_apply]
      have cc' : |((pilotHits A H f hp:ℝ)-(pilotTrace A H).card/(h:ℝ))-
          ((pilotHits A P f hp:ℝ)-(pilotTrace A P).card/(h:ℝ))| ≤
          2*Real.sqrt (4*δ*(A.card:ℝ)*chainNetB C δ u v) := by
        rw [← count H,← count P,liftEq]
        exact cc
      have cardB : |((pilotTrace A H).card:ℝ)-(pilotTrace A P).card|≤δ*A.card := by
        have Hdist := abs_card_sub_le_separation HH X
        have cardHH : HH.card=(pilotTrace A H).card := card_map _
        have cardX : X.card=(pilotTrace A P).card := by rw [← liftEq,card_map]
        rw [cardHH,cardX] at Hdist
        exact Hdist.trans dist
      let qH : ℝ := (pilotTrace A H).card
      let qP : ℝ := (pilotTrace A P).card
      let cH : ℝ := (pilotHits A H f hp:ℝ)-qH/h
      let cP : ℝ := (pilotHits A P f hp:ℝ)-qP/h
      have eta_l := (eta_bounds (b := (h:ℝ)) (by exact_mod_cast hh) hl).2.2.1
      have H1 : -lam*(cH-cP)≤lam*(2*Real.sqrt (4*δ*(A.card:ℝ)*chainNetB C δ u v)) := by
        have absB := (abs_le.mp cc').1
        have M := mul_le_mul_of_nonneg_left (neg_le_neg absB) hl
        linarith
      have H2 : (eta (h:ℝ) lam-lam)*(qH-qP)/h ≤
          (lam-eta (h:ℝ) lam)*δ*A.card/h := by
        have absB := (abs_le.mp cardB).1
        have M := mul_le_mul_of_nonneg_left (neg_le_neg absB) (sub_nonneg.mpr eta_l)
        apply div_le_div_of_nonneg_right _ hr.le
        linarith
      have eq : pilotScore A H f hp lam-pilotScore A P f hp lam =
        -lam*(cH-cP)+(eta (h:ℝ) lam-lam)*(qH-qP)/h := by
          unfold pilotScore cH cP qH qP
          ring
      unfold pilotChainError
      linarith only [eq,H1,H2]

end Vale.CompanionUpper
