import CompanionClip
namespace Vale.CompanionUpper
open Finset Vale.WindowUpper Vale.CompanionLarge
open scoped BigOperators

/-- Exact pilot labels in the nested uniform-colour experiment:
first h colours are accepted in the pilot, then colour zero retained.
No independence of geometric trace events is assumed. -/
def pilotSet {n b : ℕ} (h : ℕ) (w : Fin n → Fin b) : Finset (Fin n) :=
  univ.filter (fun j => (w j).val < h)

abbrev pilotFiber {n b : ℕ} (h : ℕ) (A : Finset (Fin n)) :=
  {w : Fin n → Fin b // pilotSet h w = A}

abbrev pilotComplement {n : ℕ} (A : Finset (Fin n)) :=
  {j : Fin n // j ∉ A}

/-- Exact finite bijection between words with a specified pilot set and
independent assignments of the h pilot colours and b−h other colours. -/
def pilotFiberEquiv {n b h : ℕ} (hb : h ≤ b) (A : Finset (Fin n)) :
    pilotFiber (b := b) h A ≃ ((↥A → Fin h) × (pilotComplement A → Fin (b-h))) where
  toFun w :=
    (fun j => ⟨(w.val j.val).val, by
         have hj : j.val ∈ pilotSet h w.val := w.property.symm ▸ j.property
         exact (mem_filter.mp hj).2⟩,
     fun j => ⟨(w.val j.val).val-h, by
         have hj : ¬ (w.val j.val).val < h := by
           intro hh
           apply j.property
           have hp : j.val ∈ pilotSet h w.val := mem_filter.mpr ⟨mem_univ _,hh⟩
           exact Eq.mp (congrArg (fun S : Finset (Fin n) => j.val ∈ S) w.property) hp
         have hw := (w.val j.val).isLt
         omega⟩)
  invFun p := ⟨fun j => if hj : j ∈ A then
      ⟨(p.1 ⟨j,hj⟩).val,lt_of_lt_of_le (p.1 ⟨j,hj⟩).isLt hb⟩
    else ⟨h+(p.2 ⟨j,hj⟩).val,by have H := (p.2 ⟨j,hj⟩).isLt; omega⟩,by
      ext j
      simp only [pilotSet,mem_filter,mem_univ,true_and]
      by_cases hj : j ∈ A <;> simp [hj]⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ A
    · simp [hj]
    · have hj' : ¬ (w.val j).val < h := by
        intro hh
        exact hj (w.property ▸ (mem_filter.mpr ⟨mem_univ _,hh⟩))
      simp only [hj,dite_false]
      exact Fin.ext (by simp; omega)
  right_inv p := by
    apply Prod.ext
    · funext j
      apply Fin.ext
      simp [j.property]
    · funext j
      apply Fin.ext
      simp [j.property]

/-- Pilot size distribution: each specified pilot set of M sites has
exactly h^M (b−h)^(n−M) original b-colour words. -/
theorem pilotFiber_card {n b h : ℕ} (hb : h ≤ b) (A : Finset (Fin n)) :
    Fintype.card (pilotFiber (b := b) h A) = h^A.card*(b-h)^(n-A.card) := by
  classical
  rw [Fintype.card_congr (pilotFiberEquiv hb A),Fintype.card_prod,Fintype.card_fun,Fintype.card_fun]
  simp only [Fintype.card_fin,Fintype.card_coe]
  have eq : Fintype.card (pilotComplement A) = n-A.card := by
    change Fintype.card {j : Fin n // j ∉ A} = n-A.card
    rw [Fintype.card_subtype_compl]
    simp
  rw [eq]

/-- Exact conditional sum identity, also when the conditioning fibre has
zero probability (both sides are then zero). -/
theorem pilotFiber_sum {n b h : ℕ} (hb : h ≤ b) (A : Finset (Fin n))
    (G : (↥A → Fin h) → ℝ) :
    (∑ w : pilotFiber (b := b) h A, G ((pilotFiberEquiv hb A w).1)) =
      ((b-h:ℕ):ℝ)^(n-A.card) * (∑ f, G f) := by
  classical
  rw [← (pilotFiberEquiv hb A).symm.sum_comp (fun w => G ((pilotFiberEquiv hb A w).1)) ]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,sum_const,nsmul_eq_mul,← mul_sum]
  have eq : Fintype.card (pilotComplement A) = n-A.card := by
    change Fintype.card {j : Fin n // j ∉ A} = n-A.card
    rw [Fintype.card_subtype_compl]
    simp
  rw [card_univ,Fintype.card_fun,eq,Fintype.card_fin,Nat.cast_pow]

/-- First exposing the pilot set, then the colour choices on it, gives
the original iid uniform law exactly. -/
def pilotSigmaEquiv {n b : ℕ} (h : ℕ) :
    (Fin n → Fin b) ≃ (Σ A : Finset (Fin n), pilotFiber (b := b) h A) where
  toFun w := ⟨pilotSet h w,⟨w,rfl⟩⟩
  invFun z := z.2.val
  left_inv w := rfl
  right_inv z := by
    obtain ⟨A,w,e⟩ := z
    cases e
    rfl

open Classical in
noncomputable def pilotAvg {n b h : ℕ} (hb : h ≤ b)
    (G : (A : Finset (Fin n)) → (↥A → Fin h) → ℝ) : ℝ :=
    avg (fun w : Fin n → Fin b => G (pilotSet h w)
      (pilotFiberEquiv hb (pilotSet h w) ⟨w,rfl⟩).1)

/-- Probability mixture formula. The weights are exactly the independent
pilot probabilities (h/b)^M (1−h/b)^(n−M). -/
theorem pilotAvg_mixture {n b h : ℕ} (hb : h ≤ b) (bpos : 0 < b) (hpos : 0 < h)
    (G : (A : Finset (Fin n)) → (↥A → Fin h) → ℝ) :
    pilotAvg hb G = ∑ A : Finset (Fin n),
       ((h:ℝ)/b)^A.card * (((b-h:ℕ):ℝ)/b)^(n-A.card) *
       ((∑ f, G A f)/(h:ℝ)^A.card) := by
  classical
  have bp : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bpos.ne'
  have hp : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  unfold pilotAvg avg
  have heq (w : Fin n → Fin b) :
      G (pilotSet h w) (pilotFiberEquiv hb (pilotSet h w) ⟨w,rfl⟩).1 =
      (fun z : Σ A : Finset (Fin n), pilotFiber (b := b) h A =>
        G z.1 (pilotFiberEquiv hb z.1 z.2).1) (pilotSigmaEquiv h w) := rfl
  simp_rw [heq]
  rw [Equiv.sum_comp (pilotSigmaEquiv h) (fun z : Σ A : Finset (Fin n), pilotFiber (b := b) h A => G z.1 (pilotFiberEquiv hb z.1 z.2).1), Fintype.sum_sigma]
  simp_rw [pilotFiber_sum hb]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro A _
  have acard : A.card ≤ n := by simpa using A.card_le_univ
  rw [div_pow,div_pow,div_eq_mul_inv]
  have bn : (b:ℝ)^n = (b:ℝ)^A.card * (b:ℝ)^(n-A.card) := by
    rw [← pow_add,Nat.add_sub_of_le acard]
  rw [bn]
  field_simp

def pilotTrace {n : ℕ} (A H : Finset (Fin n)) : Finset ↥A :=
  univ.filter (fun j => j.val ∈ H)

def pilotHits {n h : ℕ} (A H : Finset (Fin n)) (f : ↥A → Fin h)
    (hp : 0 < h) : ℕ :=
  ((pilotTrace A H).filter (fun j => f j = ⟨0,hp⟩)).card

theorem pilotTrace_card {n : ℕ} (A H : Finset (Fin n)) :
    (pilotTrace A H).card = (A∩H).card := by
  classical
  have e : (pilotTrace A H).image Subtype.val = A∩H := by
    ext j
    simp only [mem_image,pilotTrace,mem_filter,mem_univ,true_and,mem_inter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨ha,hH⟩
      exact ⟨⟨j,ha⟩,hH,rfl⟩
  rw [← e,card_image_of_injective _ Subtype.val_injective]

/-- In the original uniform word, the zero-colour counts are exactly
the counts of zero on the pilot, not merely a distributional surrogate. -/
theorem pilotHits_eq {n b h : ℕ} (hb : h ≤ b) (hp : 0 < h) (bp : 0 < b)
    (A H : Finset (Fin n)) (w : pilotFiber (b := b) h A) :
    pilotHits A H (pilotFiberEquiv hb A w).1 hp =
      hits H (⟨0,bp⟩ : Fin b) w.val := by
  classical
  have e : ((pilotTrace A H).filter
       (fun j => (pilotFiberEquiv hb A w).1 j = ⟨0,hp⟩)).image Subtype.val =
       H.filter (fun j => w.val j = ⟨0,bp⟩) := by
    ext j
    simp only [mem_image,mem_filter, pilotTrace,mem_univ,true_and]
    constructor
    · rintro ⟨a,⟨ha,hz⟩,rfl⟩
      refine ⟨ha,Fin.ext ?_⟩
      exact congrArg (fun z : Fin h => z.val) hz
    · rintro ⟨hj,hz⟩
      have hv : (w.val j).val = 0 := congrArg Fin.val hz
      have ha : j ∈ A := by
        rw [← w.property]
        exact mem_filter.mpr ⟨mem_univ _,by rw [hv]; exact hp⟩
      exact ⟨⟨j,ha⟩,⟨hj,Fin.ext hv⟩,rfl⟩
  unfold pilotHits hits
  rw [← e,card_image_of_injective _ Subtype.val_injective]

noncomputable def pilotScore {n h : ℕ} (A H : Finset (Fin n))
    (f : ↥A → Fin h) (hp : 0 < h) (lam : ℝ) : ℝ :=
    eta (h:ℝ) lam * ((pilotTrace A H).card:ℝ)/h -
      lam*(pilotHits A H f hp:ℝ)

/-- Deterministic score transfer from a well-approximating pilot.
Its error is expressed as a one-sided mean inequality, exactly the only
place the pilot sampling concentration is needed. -/
theorem pilotScore_transfer {n b h : ℕ} (hb : h ≤ b) (hp : 0 < h) (bp : 0 < b)
    (A H : Finset (Fin n)) (w : pilotFiber (b := b) h A)
    (lam err : ℝ)
    (good : eta (b:ℝ) lam*(H.card:ℝ)/b ≤
      eta (h:ℝ) lam*(A∩H).card/h+err) :
    score H (⟨0,bp⟩ : Fin b) w.val lam ≤
      pilotScore A H (pilotFiberEquiv hb A w).1 hp lam + err := by
  unfold score pilotScore
  rw [pilotTrace_card,pilotHits_eq hb hp bp]
  linarith

/-- The manuscript's pilot error is uniformly bounded even for m≫J:
eta_b*sqrt(m J / h) ≤ 8 once h≥Q⁴. -/
theorem pilot_error_size {b h lam m J : ℝ} (hb : 2 ≤ b) (hl : 0 ≤ lam)
    (hm : 0 ≤ m) (hJ : 2 ≤ J) (hQ : (2+J)^4 ≤ h)
    (etaSize : eta b lam*Real.sqrt m ≤ 8*Real.sqrt J) :
    eta b lam * Real.sqrt (m*J/h) ≤ 8 := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity : 0 < (2+J)^4) hQ
  have js : 0 ≤ J := by linarith
  have Qpos : 0 ≤ 2+J := by linarith
  have sqrtH : (2+J)^2 ≤ Real.sqrt h := by
    have H := Real.sqrt_le_sqrt hQ
    rw [show (2+J)^4=((2+J)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at H
    exact H
  have JH : J ≤ Real.sqrt h := by
    apply le_trans _ sqrtH
    nlinarith [sq_nonneg J]
  rw [Real.sqrt_div (mul_nonneg hm js),Real.sqrt_mul hm,← mul_div_assoc,← mul_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).2
  have H := mul_le_mul_of_nonneg_right etaSize (Real.sqrt_nonneg J)
  rw [show 8*Real.sqrt J*Real.sqrt J=8*J by rw [mul_assoc,Real.mul_self_sqrt js]] at H
  linarith

/-- Conversion of actual pilot count error to the uniform additive score
error, using the exact eta monotonicity proved in CompanionClip. -/
theorem pilot_drift_from_sampling {b h lam m J C x y : ℝ}
    (hh : 2 ≤ h) (hb : h ≤ b) (hl : 0 ≤ lam) (hm : 0 ≤ m)
    (hJ : 2 ≤ J) (hQ : (2+J)^4 ≤ h) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (etaSize : eta b lam*Real.sqrt m ≤ 8*Real.sqrt J)
    (sampling : h/b*x-y ≤ C*Real.sqrt (m*h*J)) :
    eta b lam*x/b ≤ eta h lam*y/h+8*C := by
  have hp : 0 < h := by linarith
  have bp : 0 < b := hp.trans_le hb
  have en := (eta_bounds (hh.trans hb) hl).1
  have mono := eta_antitone hh hb hl
  have sb := pilot_error_size (hh.trans hb) hl hm hJ hQ etaSize
  have js : 0 ≤ J := by linarith
  have eh : Real.sqrt (m*h*J)/h = Real.sqrt (m*J/h) := by
    rw [show m*h*J=m*J*h by ring,Real.sqrt_mul (mul_nonneg hm js),
      Real.sqrt_div (mul_nonneg hm js)]
    have sp := Real.sqrt_pos.2 hp
    field_simp
    rw [Real.sq_sqrt hp.le]
  have H := mul_le_mul_of_nonneg_left sampling (div_nonneg en hp.le)
  have H1 : eta b lam*x/b - eta b lam*y/h ≤
      C*(eta b lam*Real.sqrt (m*J/h)) := by
    calc
      _ = eta b lam/h*(h/b*x-y) := by field_simp
      _ ≤ eta b lam/h*(C*Real.sqrt (m*h*J)) := H
      _ = _ := by rw [← eh]; ring
  have H2 := mul_le_mul_of_nonneg_left sb hC
  have H3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right mono hy) hp.le
  linarith

/-- Fixed-trace exponential normalization after conditioning on the
pilot. The proof reindexes the actual uniform word MGF, preserving
both pilot traces and retained counts. -/
theorem pilotScore_mgf {n h : ℕ} (A H : Finset (Fin n)) (hp : 0 < h)
    (lam : ℝ) :
    (∑ f : ↥A → Fin h, Real.exp (pilotScore A H f hp lam))/(h:ℝ)^A.card = 1 := by
  classical
  let e : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
  let W := e.arrowCongr (Equiv.refl (Fin h))
  let T := (pilotTrace A H).map e.toEmbedding
  have point (f : ↥A → Fin h) : pilotScore A H f hp lam =
      score T (⟨0,hp⟩:Fin h) (W f) lam := by
    unfold pilotScore score pilotHits hits
    rw [card_map]
    have eq : (T.filter (fun j => W f j = ⟨0,hp⟩)).card =
        ((pilotTrace A H).filter (fun j => f j=⟨0,hp⟩)).card := by
      unfold T
      rw [filter_map,card_map]
      simp [W,Function.comp_def,Equiv.arrowCongr_apply]
    rw [eq]
  simp_rw [point]
  have eq := Equiv.sum_comp W (fun w => Real.exp (score T (⟨0,hp⟩:Fin h) w lam))
  change (∑ f : ↥A → Fin h, Real.exp (score T ⟨0,hp⟩ (W f) lam)) = _ at eq
  rw [eq]
  exact score_mgf hp T _ lam

open Classical in
/-- Conditional Markov inequality for any fixed representative on the
pilot; no dependence hypothesis on other representatives. -/
theorem pilotScore_tail {n h : ℕ} (A H : Finset (Fin n)) (hp : 0 < h)
    (lam u : ℝ) :
    (∑ f : ↥A → Fin h, if u ≤ pilotScore A H f hp lam then (1:ℝ) else 0)/(h:ℝ)^A.card
      ≤ Real.exp (-u) := by
  have pt (f : ↥A → Fin h) :
      (if u ≤ pilotScore A H f hp lam then (1:ℝ) else 0) ≤
        Real.exp (-u)*Real.exp (pilotScore A H f hp lam) := by
    rw [← Real.exp_add]
    split_ifs with hs
    · rw [← Real.exp_zero,Real.exp_le_exp]; linarith
    · positivity
  calc
    _ ≤ (∑ f : ↥A → Fin h, Real.exp (-u)*Real.exp (pilotScore A H f hp lam))/(h:ℝ)^A.card :=
      div_le_div_of_nonneg_right (sum_le_sum (fun f _ => pt f)) (by positivity)
    _ = _ := by rw [← mul_sum,mul_div_assoc,pilotScore_mgf A H hp lam,mul_one]

/-- The pilot chaining error in the paper has a uniform, explicit
bound. This is the deterministic analytic step, not a concentration
estimate for the chain. The chosen delta is Q^(-8). -/
theorem pilot_net_error_size {h lam m J C : ℝ}
    (hh : 0 ≤ h) (hl : 0 ≤ lam) (hm : 0 ≤ m) (hJ : 2 ≤ J) (hC : 0 ≤ C)
    (hQ : h ≤ 2*(2+J)^4)
    (lambdaSize : lam*Real.sqrt m ≤ 24*Real.sqrt J*Real.log (2+J))
    (shiftSize : (lam-eta h lam)*m ≤ 192*J*Real.log (2+J)) :
    C*lam*Real.sqrt (m*h/((2+J)^8)*J) +
      4*(lam-eta h lam)*m/((2+J)^8) ≤ 48*C+768 := by
  let Q := 2+J
  have Q4 : 4 ≤ Q := by dsimp [Q]; linarith
  have Qp : 0 < Q := by linarith
  have Q1 : 1 ≤ Q := by linarith
  have js : 0 ≤ J := by linarith
  have lQ : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos Qp).trans (by linarith)
  have lQ0 : 0 ≤ Real.log Q := Real.log_nonneg Q1
  have JQ : J ≤ Q := by dsimp [Q]; linarith
  have prodQ : J*Real.log Q ≤ Q^2 := by
    calc
      _ ≤ Q*Q := mul_le_mul JQ lQ lQ0 Qp.le
      _ = _ := by ring
  have err1 : lam*Real.sqrt (m*h/Q^8*J) ≤ 48 := by
    have hs : h/Q^8 ≤ (2/Q^2)^2 := by
      apply (div_le_iff₀ (pow_pos Qp _)).2
      have eq : (2/Q^2)^2 * Q^8 = 4*Q^4 := by field_simp; ring
      rw [eq]
      exact hQ.trans (by linarith [pow_nonneg Qp.le 4])
    have sr : Real.sqrt (h/Q^8) ≤ 2/Q^2 := by
      have H := Real.sqrt_le_sqrt hs
      rwa [Real.sqrt_sq (by positivity)] at H
    rw [show m*h/Q^8*J=m*J*(h/Q^8) by ring,
      Real.sqrt_mul (mul_nonneg hm js), Real.sqrt_mul hm, ← mul_assoc, ← mul_assoc]
    have H : lam*Real.sqrt m*Real.sqrt J ≤ 24*(J*Real.log Q) := by
      have H := mul_le_mul_of_nonneg_right lambdaSize (Real.sqrt_nonneg J)
      rw [show 24*Real.sqrt J*Real.log Q*Real.sqrt J=24*(J*Real.log Q) by
        calc
          _ = 24*(Real.sqrt J*Real.sqrt J)*Real.log Q := by ring
          _ = _ := by rw [Real.mul_self_sqrt js]; ring] at H
      exact H
    calc
      _ ≤ (24*(J*Real.log Q))*(2/Q^2) :=
        mul_le_mul H sr (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (24*Q^2)*(2/Q^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prodQ (by norm_num)) (by positivity)
      _ = 48 := by field_simp; norm_num
  have err2 : 4*(lam-eta h lam)*m/Q^8 ≤ 768 := by
    apply (div_le_iff₀ (pow_pos Qp _)).2
    have h8 : Q^2 ≤ Q^8 := pow_le_pow_right₀ Q1 (by norm_num)
    linarith only [prodQ.trans h8,shiftSize]
  change C*lam*Real.sqrt (m*h/Q^8*J)+4*(lam-eta h lam)*m/Q^8 ≤ _
  rw [mul_assoc C]
  linarith only [mul_le_mul_of_nonneg_left err1 hC,err2]

noncomputable def pilotWeight {n : ℕ} (b h : ℕ) (A : Finset (Fin n)) : ℝ :=
  ((h:ℝ)/b)^A.card * (((b-h:ℕ):ℝ)/b)^(n-A.card)

noncomputable def onPilotAvg {n h : ℕ} {A : Finset (Fin n)}
    (f : (↥A → Fin h) → ℝ) : ℝ := (∑ w, f w)/(h:ℝ)^A.card

theorem onPilotAvg_one {n h : ℕ} (A : Finset (Fin n)) (hp : 0 < h) :
    onPilotAvg (A := A) (fun _w : ↥A → Fin h => (1:ℝ)) = 1 := by
  have hn : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp [onPilotAvg,hn]

theorem onPilotAvg_mono {n h : ℕ} {A : Finset (Fin n)}
    {F G : (↥A → Fin h) → ℝ} (H : ∀ f, F f ≤ G f) :
    onPilotAvg F ≤ onPilotAvg G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun f _ => H f)) (by positivity)

theorem onPilotAvg_add {n h : ℕ} {A : Finset (Fin n)}
    (F G : (↥A → Fin h) → ℝ) :
    onPilotAvg (fun f => F f+G f) = onPilotAvg F+onPilotAvg G := by
  simp [onPilotAvg,sum_add_distrib,add_div]

theorem onPilotAvg_sum {n h : ℕ} {A : Finset (Fin n)} {ι : Type*}
    (S : Finset ι) (F : ι → (↥A → Fin h) → ℝ) :
    onPilotAvg (fun f => ∑ i ∈ S, F i f) = ∑ i ∈ S, onPilotAvg (F i) := by
  simp only [onPilotAvg,div_eq_mul_inv]
  rw [sum_comm, sum_mul]

theorem pilotWeight_mass {n b h : ℕ} (hb : h ≤ b) (bp : 0 < b) (hp : 0 < h) :
    ∑ A : Finset (Fin n), pilotWeight b h A = 1 := by
  have H := pilotAvg_mixture (n := n) hb bp hp (fun _ _ => 1)
  have bp' : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  have H1 : pilotAvg (n := n) hb (fun _ _ => 1) = 1 := by
    simp [pilotAvg,avg,bp']
  rw [H1] at H
  change 1 = ∑ A : Finset (Fin n), pilotWeight b h A * onPilotAvg (A := A) (fun _w => 1) at H
  simp_rw [onPilotAvg_one _ hp,mul_one] at H
  exact H.symm

open Classical in
/-- Exact conditional pilot assembly. The remaining stochastic inputs
are a pilot sampling bound and a chaining bound. The result does not
assume independence of trace events, and no n-dependent union count
appears apart from the specified net cardinality. -/
theorem pilot_supremum_from_deviations {n b h : ℕ} (hb : h ≤ b) (bp : 0 < b) (hp : 0 < h)
    (T : Finset (Finset (Fin n))) (lam u errP errC epsP epsC M : ℝ)
    (good : Finset (Fin n) → Prop)
    (net : Finset (Fin n) → Finset (Finset (Fin n)))
    (badChain : (A : Finset (Fin n)) → (↥A → Fin h) → Prop)
    (hε : 0 ≤ epsC) (hM : 0 ≤ M)
    (pilotExcept : (∑ A : Finset (Fin n), if ¬ good A then pilotWeight b h A else 0) ≤ epsP)
    (drift : ∀ A, good A → ∀ H ∈ T,
      eta (b:ℝ) lam*(H.card:ℝ)/b ≤ eta (h:ℝ) lam*(A∩H).card/h+errP)
    (netCount : ∀ A, good A → ((net A).card:ℝ) ≤ M)
    (chainExcept : ∀ A, good A →
      onPilotAvg (fun f => if badChain A f then (1:ℝ) else 0) ≤ epsC)
    (approx : ∀ A, good A → ∀ f, ¬ badChain A f → ∀ H ∈ T, ∃ X ∈ net A,
      pilotScore A H f hp lam ≤ pilotScore A X f hp lam+errC) :
    avg (fun w : Fin n → Fin b =>
      if ∃ H ∈ T, u ≤ score H (⟨0,bp⟩ : Fin b) w lam then 1 else 0)
    ≤ epsP+epsC+M*Real.exp (-(u-errP-errC)) := by
  let F (A : Finset (Fin n)) (f : ↥A → Fin h) : ℝ :=
    if ∃ H ∈ T, u ≤ eta (b:ℝ) lam*(H.card:ℝ)/b-lam*(pilotHits A H f hp:ℝ)
    then 1 else 0
  have eq : avg (fun w : Fin n → Fin b =>
      if ∃ H ∈ T, u ≤ score H (⟨0,bp⟩ : Fin b) w lam then 1 else 0) =
      pilotAvg hb F := by
    unfold pilotAvg
    congr 1
    funext w
    dsimp only [F,score]
    simp_rw [pilotHits_eq hb hp bp (pilotSet h w)]
    rfl
  have f1 (A : Finset (Fin n)) : onPilotAvg (F A) ≤ 1 := by
    rw [← onPilotAvg_one A hp]
    apply onPilotAvg_mono
    intro f
    simp only [F]
    split_ifs <;> norm_num
  let V := epsC+M*Real.exp (-(u-errP-errC))
  have Vn : 0 ≤ V := by dsimp [V]; positivity
  have fgood (A : Finset (Fin n)) (ha : good A) : onPilotAvg (F A) ≤ V := by
    let B (f : ↥A → Fin h) : ℝ := if badChain A f then 1 else 0
    let I (X : Finset (Fin n)) (f : ↥A → Fin h) : ℝ :=
      if u-errP-errC ≤ pilotScore A X f hp lam then 1 else 0
    have In (X : Finset (Fin n)) (f : ↥A → Fin h) : 0 ≤ I X f := by
      simp only [I]; split_ifs <;> norm_num
    have point (f : ↥A → Fin h) : F A f ≤ B f + ∑ X ∈ net A, I X f := by
      have sumNon := sum_nonneg (s := net A) (fun X _ => In X f)
      simp only [F,B]
      split_ifs with he hc hc
      · linarith
      · obtain ⟨H,hHT,hbound⟩ := he
        obtain ⟨X,hX,happrox⟩ := approx A ha f hc H hHT
        have Hs : u ≤ pilotScore A H f hp lam+errP := by
          unfold pilotScore
          rw [pilotTrace_card]
          linarith [drift A ha H hHT]
        have hx : u-errP-errC ≤ pilotScore A X f hp lam := by linarith
        have hI : I X f = 1 := if_pos hx
        have hsum := single_le_sum (f := fun X => I X f) (fun X _ => In X f) hX
        rw [hI] at hsum
        linarith
      · linarith
      · linarith
    calc
      _ ≤ onPilotAvg (fun f => B f+∑ X ∈ net A,I X f) := onPilotAvg_mono point
      _ = onPilotAvg B + ∑ X ∈ net A,onPilotAvg (I X) := by rw [onPilotAvg_add,onPilotAvg_sum]
      _ ≤ epsC + ∑ _X ∈ net A, Real.exp (-(u-errP-errC)) := by
        apply add_le_add (chainExcept A ha)
        exact sum_le_sum (fun X _ => pilotScore_tail A X hp lam _)
      _ = epsC+((net A).card:ℝ)*Real.exp (-(u-errP-errC)) := by simp
      _ ≤ V := by dsimp [V]; exact add_le_add_right (mul_le_mul_of_nonneg_right (netCount A ha) (Real.exp_pos _).le) _
  rw [eq,pilotAvg_mixture hb bp hp]
  change ∑ A : Finset (Fin n), pilotWeight b h A*onPilotAvg (F A) ≤ _
  calc
    _ ≤ ∑ A : Finset (Fin n), ((if ¬ good A then pilotWeight b h A else 0)+pilotWeight b h A*V) := by
      apply sum_le_sum
      intro A _
      have wn : 0 ≤ pilotWeight b h A := by unfold pilotWeight; positivity
      by_cases ha : good A
      · simp only [ha,not_true_eq_false,ite_false,zero_add]
        exact mul_le_mul_of_nonneg_left (fgood A ha) wn
      · simp only [ha,not_false_eq_true,ite_true]
        have H := mul_le_mul_of_nonneg_left (f1 A) wn
        have H2 := mul_nonneg wn Vn
        linarith
    _ = (∑ A : Finset (Fin n), if ¬good A then pilotWeight b h A else 0)+V := by
      rw [sum_add_distrib,← sum_mul,pilotWeight_mass hb bp hp,one_mul]
    _ ≤ _ := by dsimp [V]; linarith

end Vale.CompanionUpper
