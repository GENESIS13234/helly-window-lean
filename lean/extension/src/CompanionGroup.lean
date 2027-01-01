import CompanionLarge
import CompanionClip
namespace Vale.CompanionUpper
open Finset Vale.WindowUpper Vale.CompanionLarge
open scoped BigOperators
noncomputable def unionTraces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {E : Set V} (P : Fin n → ↥E) (h : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (fun A => ∃ U : Finset (Cap V), U.card ≤ h ∧ U.biUnion (capTrace P) = A)

theorem empty_mem_unionTraces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {E : Set V} (P : Fin n → ↥E) (h : ℕ) :
    ∅ ∈ unionTraces P h := by
  classical
  unfold unionTraces
  exact mem_filter.mpr ⟨mem_univ _, ∅, by simp, by simp⟩

theorem groupedFailure {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (w : Fin n → Fin r) (bad : WindowFail E t P w) :
    ∃ (C : Finset (Fin r)) (F : Fin r → Finset (Fin n)),
      C.card ≤ h ∧ (∀ a ∈ C, F a ∈ unionTraces P h) ∧
      n ≤ ∑ a ∈ C, (F a).card ∧ (∑ a ∈ C, hits (F a) a w) ≤ t := by
  classical
  obtain ⟨D,lim,fail⟩ := bad
  obtain ⟨S,sz,cover,charge⟩ := failureCaps E helly.1 P w D fail
  let C := S.image Prod.fst
  let sets (a : Fin r) := (S.filter (fun z => z.1=a)).image Prod.snd
  let F (a : Fin r) := (sets a).biUnion (capTrace P)
  have all : univ ⊆ C.biUnion F := by
    intro j _
    obtain ⟨z,hz,hit⟩ := cover (P j).val (P j).property
    exact mem_biUnion.mpr ⟨z.1,mem_image_of_mem Prod.fst hz,
      mem_biUnion.mpr ⟨z.2,mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hz,rfl⟩),
        (mem_capTrace _ _ _).mpr hit⟩⟩
  have nle : n ≤ ∑ a ∈ C, (F a).card := by
    have hc := (card_le_card all).trans card_biUnion_le
    simpa only [card_univ,Fintype.card_fin] using hc
  let G (a : Fin r) := (F a).filter (fun j => w j=a)
  have disj : (↑C : Set (Fin r)).PairwiseDisjoint G := by
    intro a ha b hb hab
    change Disjoint (G a) (G b)
    rw [Finset.disjoint_left]
    intro j ja jb
    exact hab ((mem_filter.mp ja).2.symm.trans (mem_filter.mp jb).2)
  have sub : C.biUnion G ⊆ D := by
    intro j hj
    obtain ⟨a,ha,ja⟩ := mem_biUnion.mp hj
    obtain ⟨ja,hw⟩ := mem_filter.mp ja
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp ja
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact charge z (mem_filter.mp hz).1 j (hw.trans (mem_filter.mp hz).2.symm)
      ((mem_capTrace _ _ _).mp hit)
  refine ⟨C,F,card_image_le.trans sz,?_,nle,?_⟩
  · intro a _
    unfold unionTraces
    exact mem_filter.mpr ⟨mem_univ _, sets a, card_image_le.trans ((card_filter_le _ _).trans sz), rfl⟩
  · change ∑ a ∈ C, (G a).card ≤ t
    rw [← card_biUnion disj]
    exact (card_le_card sub).trans lim

theorem groupedFailureScore {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (w : Fin n → Fin r) (bad : WindowFail E t P w)
    (lam : ℝ) (hl : 0 ≤ lam) (he : 0 ≤ eta (r:ℝ) lam) :
    ∃ (C : Finset (Fin r)) (F : Fin r → Finset (Fin n)),
      C.card ≤ h ∧ (∀ a ∈ C, F a ∈ unionTraces P h) ∧
      eta (r:ℝ) lam * ((n:ℝ)/r) - lam*(t:ℝ) ≤
        ∑ a ∈ C, score (F a) a w lam := by
  obtain ⟨C,F,Csz,mem,nsize,tbound⟩ := groupedFailure E helly P w bad
  refine ⟨C,F,Csz,mem,?_⟩
  have ns : (n:ℝ) ≤ ∑ a ∈ C, ((F a).card:ℝ) := by exact_mod_cast nsize
  have ts : (∑ a ∈ C, (hits (F a) a w : ℝ)) ≤ t := by exact_mod_cast tbound
  simp only [score, sum_sub_distrib, ← sum_div, ← mul_sum]
  rw [← mul_div_assoc]
  exact sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ns he) (Nat.cast_nonneg r))
    (mul_le_mul_of_nonneg_left ts hl)

/-- Truncation and integer rounding cost at most one unit per selected
colour. Scores of empty traces are zero, so negative scores can be discarded. -/
theorem roundGroupedScores {n r h : ℕ} (T : Finset (Finset (Fin n)))
    (emptyT : ∅ ∈ T) (w : Fin n → Fin r) (lam J : ℝ) (hJ : 0 ≤ J)
    (C : Finset (Fin r)) (F : Fin r → Finset (Fin n))
    (Csz : C.card ≤ h) (Fmem : ∀ a ∈ C, F a ∈ T)
    (bound : J-32 ≤ ∑ a ∈ C, score (F a) a w lam) :
    ∃ k : Fin r → ℕ, (∀ a ∈ C, (k a : ℝ) ≤ J) ∧
      (∀ a ∈ C, ∃ A ∈ T, (k a:ℝ) ≤ score A a w lam) ∧
      J-32-(h:ℝ) ≤ ∑ a ∈ C, (k a:ℝ) := by
  classical
  let x (a : Fin r) := max 0 (score (F a) a w lam)
  let y (a : Fin r) := min J (x a)
  have xn (a : Fin r) : 0 ≤ x a := le_max_left _ _
  have yn (a : Fin r) : 0 ≤ y a := le_min hJ (xn a)
  have ysum : J-32 ≤ ∑ a ∈ C, y a := by
    by_cases cut : ∃ a ∈ C, J ≤ x a
    · obtain ⟨a,ha,hle⟩ := cut
      have hl : J = y a := (min_eq_left hle).symm
      have hsum := Finset.single_le_sum (f := y) (fun b _ => yn b) ha
      linarith
    · have eq : ∀ a ∈ C, y a = x a := fun a ha =>
        min_eq_right (le_of_not_ge (fun hh => cut ⟨a,ha,hh⟩))
      rw [sum_congr rfl eq]
      exact bound.trans (sum_le_sum (fun a _ => le_max_right _ _))
  let k (a : Fin r) := ⌊y a⌋₊
  have floorle (a : Fin r) : (k a:ℝ) ≤ y a := Nat.floor_le (yn a)
  have floorgt (a : Fin r) : y a ≤ (k a:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine ⟨k,(fun a _ => (floorle a).trans (min_le_left _ _)),?_,?_⟩
  · intro a ha
    have hle := (floorle a).trans (min_le_right J (x a))
    by_cases hs : 0 ≤ score (F a) a w lam
    · exact ⟨F a,Fmem a ha,by simpa [x,max_eq_right hs] using hle⟩
    · refine ⟨∅,emptyT,?_⟩
      have hz : x a = 0 := max_eq_left (le_of_not_ge hs)
      rw [hz] at hle
      simpa [score,hits] using hle
  · have hsum := sum_le_sum (s := C) (fun a _ => floorgt a)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
    have hsize : (C.card:ℝ) ≤ h := by exact_mod_cast Csz
    linarith

open Classical in
theorem jointSelectedScores {n r h : ℕ} (hr : 0 < r)
    (T : Finset (Finset (Fin n))) (lam J K : ℝ) (hl : 0 ≤ lam)
    (hK : 1 ≤ K) (C : Finset (Fin r)) (k : Fin r → ℕ)
    (Csz : C.card ≤ h) (kle : ∀ a ∈ C, (k a:ℝ) ≤ J)
    (tail : ∀ a : Fin r, ∀ u : ℝ, 0 ≤ u → u ≤ J →
      avg (fun w : Fin n → Fin r => if ∃ A ∈ T, u ≤ score A a w lam then 1 else 0)
        ≤ K*Real.exp (-u)) :
    avg (fun w : Fin n → Fin r =>
      if ∀ a ∈ C, ∃ A ∈ T, (k a:ℝ) ≤ score A a w lam then 1 else 0) ≤
      K^h * Real.exp (-(∑ a ∈ C, (k a:ℝ))) := by
  let T' (a : Fin r) := if a ∈ C then T else {∅}
  let u (a : Fin r) : ℝ := if a ∈ C then k a else 0
  have emptyScore (w : Fin n → Fin r) (a : Fin r) : score ∅ a w lam = 0 := by simp [score,hits]
  have eq (w : Fin n → Fin r) :
      (∀ a ∈ C, ∃ A ∈ T, (k a:ℝ) ≤ score A a w lam) ↔
      (∀ a, ∃ A ∈ T' a, u a ≤ score A a w lam) := by
    constructor
    · intro H a
      by_cases ha : a ∈ C
      · simpa [T',u,ha] using H a ha
      · exact ⟨∅,by simp [T',ha],by simp [u,ha,emptyScore]⟩
    · intro H a ha
      simpa [T',u,ha] using H a
  have one : avg (fun _w : Fin n → Fin r => (1:ℝ)) = 1 := by
    have rp : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    simp [avg,Fintype.card_fun,rp]
  have single (a : Fin r) :
      avg (fun w : Fin n → Fin r => if ∃ A ∈ T' a, u a ≤ score A a w lam then 1 else 0)
      ≤ if a ∈ C then K*Real.exp (-(k a:ℝ)) else 1 := by
    by_cases ha : a ∈ C
    · simpa [T',u,ha] using tail a (k a:ℝ) (Nat.cast_nonneg _) (kle a ha)
    · simp [T',u,ha,emptyScore,one]
  simp_rw [eq]
  apply (joint_score_events hr T' lam hl u).trans
  calc
    _ ≤ ∏ a : Fin r, if a ∈ C then K*Real.exp (-(k a:ℝ)) else 1 := by
      apply Finset.prod_le_prod₀
      · intro a _
        unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
      · intro a _
        exact single a
    _ = K^C.card * Real.exp (-(∑ a ∈ C, (k a:ℝ))) := by
      rw [prod_ite_mem,univ_inter,prod_mul_distrib,prod_const,← Real.exp_sum, sum_neg_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK Csz) (Real.exp_pos _).le
noncomputable def smallSets {α : Type*} [Fintype α] (h : ℕ) : Finset (Finset α) := by
  classical exact univ.filter (fun A => A.card ≤ h)

/-- At most (1+|α|)^h subsets of a finite alphabet have size at most h. -/
theorem smallSets_card {α : Type*} [Fintype α] (h : ℕ) :
    (smallSets (α := α) h).card ≤ (1+Fintype.card α)^h := by
  classical
  induction h with
  | zero =>
    have H : smallSets (α := α) 0 ⊆ {∅} := by
      intro A hA
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.le_zero.mp (mem_filter.mp hA).2))
    simpa using card_le_card H
  | succ h ih =>
    let f (p : Option α × Finset α) : Finset α :=
      match p.1 with
      | none => p.2
      | some a => insert a p.2
    have sub : smallSets (α := α) (h+1) ⊆
        ((univ : Finset (Option α)).product (smallSets h)).image f := by
      intro A hA
      have hsize := (mem_filter.mp hA).2
      by_cases empty : A = ∅
      · refine mem_image.mpr ⟨(none,A),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
        simpa [smallSets,empty]
      · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
        refine mem_image.mpr ⟨(some a,A.erase a),mem_product.mpr ⟨mem_univ _,?_⟩,?_⟩
        · apply mem_filter.mpr
          exact ⟨mem_univ _,by rw [card_erase_of_mem ha]; omega⟩
        · exact insert_erase ha
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ ((univ : Finset (Option α)).product (smallSets h)).card := card_image_le
      _ = (1+Fintype.card α)*(smallSets (α := α) h).card := by simp [Nat.add_comm]
      _ ≤ (1+Fintype.card α)*(1+Fintype.card α)^h := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ,Nat.mul_comm]
noncomputable def selectedEvents {n r B : ℕ} (T : Finset (Finset (Fin n)))
    (lam J : ℝ) (h : ℕ) (A : Finset (Fin r × Fin B)) : Finset (Fin n → Fin r) := by
  classical
  exact univ.filter (fun w =>
    Set.InjOn Prod.fst (A : Set (Fin r × Fin B)) ∧ A.card ≤ h ∧
    (∀ p ∈ A, (p.2.val:ℝ) ≤ J) ∧
    J-32-(h:ℝ) ≤ ∑ p ∈ A, (p.2.val:ℝ) ∧
    ∀ p ∈ A, ∃ X ∈ T, (p.2.val:ℝ) ≤ score X p.1 w lam)

open Classical in
theorem avg_indicator_mass {n r : ℕ} (S : Finset (Fin n → Fin r)) :
    avg (fun w => if w ∈ S then (1:ℝ) else 0) = mass S := by
  unfold avg mass
  rw [sum_ite_mem,univ_inter]
  simp

theorem selectedEvents_bound {n r B h : ℕ} (hr : 0 < r)
    (T : Finset (Finset (Fin n))) (lam J K : ℝ) (hl : 0 ≤ lam) (hK : 1 ≤ K)
    (A : Finset (Fin r × Fin B))
    (tail : ∀ a : Fin r, ∀ u : ℝ, 0 ≤ u → u ≤ J →
      avg (fun w : Fin n → Fin r => if ∃ X ∈ T, u ≤ score X a w lam then 1 else 0)
          ≤ K*Real.exp (-u)) :
    mass (selectedEvents T lam J h A) ≤ K^h*Real.exp (32+(h:ℝ)-J) := by
  classical
  by_cases valid : Set.InjOn Prod.fst (A : Set (Fin r × Fin B)) ∧ A.card ≤ h ∧
    (∀ p ∈ A, (p.2.val:ℝ) ≤ J) ∧ J-32-(h:ℝ) ≤ ∑ p ∈ A, (p.2.val:ℝ)
  · obtain ⟨inj,sz,lim,sums⟩ := valid
    let C := A.image Prod.fst
    have existsPair (a : Fin r) (ha : a ∈ C) : ∃ p ∈ A, p.1=a := mem_image.mp ha
    let k (a : Fin r) : ℕ := if ha : a ∈ C then (existsPair a ha).choose.2.val else 0
    have kpair (a : Fin r) (ha : a ∈ C) : (∃ p ∈ A, p.1=a ∧ p.2.val=k a) := by
      refine ⟨(existsPair a ha).choose,(existsPair a ha).choose_spec.1,(existsPair a ha).choose_spec.2,?_⟩
      simp only [k,dif_pos ha]
    have kA (p : Fin r × Fin B) (hp : p ∈ A) : k p.1 = p.2.val := by
      obtain ⟨q,hq,he,hk⟩ := kpair p.1 (mem_image_of_mem Prod.fst hp)
      have heq : q=p := inj hq hp he
      rw [heq] at hk
      exact hk.symm
    have sum_eq : ∑ a ∈ C, (k a:ℝ) = ∑ p ∈ A, (p.2.val:ℝ) := by
      unfold C
      rw [sum_image inj]
      exact sum_congr rfl (fun p hp => by rw [kA p hp])
    have csz : C.card ≤ h := card_image_le.trans sz
    have kbound (a : Fin r) (ha : a ∈ C) : (k a:ℝ) ≤ J := by
      obtain ⟨p,hp,_,hk⟩ := kpair a ha
      rw [← hk]; exact lim p hp
    have event_iff (w : Fin n → Fin r) :
        w ∈ selectedEvents T lam J h A ↔
          ∀ a ∈ C, ∃ X ∈ T, (k a:ℝ) ≤ score X a w lam := by
      unfold selectedEvents
      simp only [mem_filter,mem_univ,true_and,inj,sz,lim,sums]
      constructor
      · intro H a ha
        obtain ⟨p,hp,he,hk⟩ := kpair a ha
        simpa only [he,hk] using H.2 p hp
      · intro H
        refine ⟨lim,?_⟩
        intro p hp
        simpa only [kA p hp] using H p.1 (mem_image_of_mem Prod.fst hp)
    rw [← avg_indicator_mass]
    simp_rw [event_iff]
    apply (jointSelectedScores hr T lam J K hl hK C k csz kbound tail).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    apply Real.exp_le_exp.mpr
    rw [sum_eq]
    linarith
  · have eq : selectedEvents (n := n) (r := r) T lam J h A = ∅ := by
      ext w
      simp only [selectedEvents,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      intro H
      exact valid ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
    rw [eq]
    simp [mass]
    positivity

open Classical in
/-- Union count for rounded score events. This reduces the small failure
probability to a one-colour supremum tail at the same clipped tilt. -/
theorem finiteHelly_failureFromScoreTail {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (hr : 0 < r) (lam J K : ℝ) (hl : 0 ≤ lam)
    (he : 0 ≤ eta (r:ℝ) lam) (hJ : 0 ≤ J) (hK : 1 ≤ K)
    (rateclip : J-32 ≤ eta (r:ℝ) lam * ((n:ℝ)/r) - lam*(t:ℝ))
    (tail : ∀ a : Fin r, ∀ u : ℝ, 0 ≤ u → u ≤ J →
      avg (fun w : Fin n → Fin r => if ∃ X ∈ unionTraces P h, u ≤ score X a w lam then 1 else 0)
          ≤ K*Real.exp (-u)) :
    mass (windowBad E r t n P) ≤
      ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h * K^h * Real.exp (32+(h:ℝ)-J) := by
  let B := ⌊J⌋₊+1
  let M := smallSets (α := Fin r × Fin B) h
  let W := selectedEvents (n := n) (r := r) (B := B) (unionTraces P h) lam J h
  have incl : windowBad E r t n P ⊆ M.biUnion W := by
    intro w hw
    have fail : WindowFail E t P w := (mem_filter.mp hw).2
    obtain ⟨C,F,csz,fmem,H⟩ := groupedFailureScore E helly P w fail lam hl he
    obtain ⟨k,kle,kex,ksum⟩ := roundGroupedScores (unionTraces P h)
      (empty_mem_unionTraces P h) w lam J hJ C F csz fmem (rateclip.trans H)
    have kB (a : ↥C) : k a.val < B := by
      exact Nat.lt_succ_of_le (Nat.le_floor ((kle a.val a.property)))
    let f (a : ↥C) : Fin r × Fin B := (a.val,⟨k a.val,kB a⟩)
    let A := univ.image f
    have f_inj : Function.Injective f := fun a b he => Subtype.ext (congrArg Prod.fst he)
    have acard : A.card = C.card := by
      rw [card_image_of_injective _ f_inj]; simp
    have inj : Set.InjOn Prod.fst (A : Set (Fin r × Fin B)) := by
      intro p hp q hq he
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      obtain ⟨b,_,rfl⟩ := mem_image.mp hq
      exact congrArg f (Subtype.ext he)
    have sumA : ∑ p ∈ A, (p.2.val:ℝ) = ∑ a ∈ C, (k a:ℝ) := by
      rw [sum_image f_inj.injOn]
      exact sum_attach C (fun a => (k a:ℝ))
    refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,acard ▸ csz⟩,?_⟩
    unfold W selectedEvents
    refine mem_filter.mpr ⟨mem_univ _,inj,acard ▸ csz,?_,sumA ▸ ksum,?_⟩
    · intro p hp
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact kle a.val a.property
    · intro p hp
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact kex a.val a.property
  have bound := smallSets_card (α := Fin r × Fin B) h
  have bM : M.card ≤ (1+r*B)^h := by simpa [M] using bound
  calc
    _ ≤ mass (M.biUnion W) := massMono incl
    _ ≤ ∑ z ∈ M, mass (W z) := massBiUnion M W
    _ ≤ ∑ _z ∈ M, K^h * Real.exp (32+(h:ℝ)-J) :=
      sum_le_sum (fun z _ => selectedEvents_bound hr _ lam J K hl hK z tail)
    _ = (M.card:ℝ) * (K^h * Real.exp (32+(h:ℝ)-J)) := by simp
    _ ≤ ((((1+r*B)^h:ℕ):ℝ)) * (K^h * Real.exp (32+(h:ℝ)-J)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bM) (by positivity)
    _ = _ := by dsimp [B]; push_cast; ring

open Classical in
/-- Crude union bound for a fixed FINITE trace family. In contrast to
the manuscript's uniform one-colour lemma, this loses T.card. -/
theorem crude_score_tail {n r : ℕ} (hr : 0 < r)
    (T : Finset (Finset (Fin n))) (a : Fin r) (lam u : ℝ) :
    avg (fun w : Fin n → Fin r => if ∃ A ∈ T, u ≤ score A a w lam then 1 else 0) ≤
      (T.card:ℝ)*Real.exp (-u) := by
  let W (A : Finset (Fin n)) : Finset (Fin n → Fin r) :=
    univ.filter (fun w => u ≤ score A a w lam)
  have eq (w : Fin n → Fin r) :
      (∃ A ∈ T, u ≤ score A a w lam) ↔ w ∈ T.biUnion W := by
    simp [W]
  simp_rw [eq]
  rw [avg_indicator_mass]
  apply (massBiUnion T W).trans
  calc
    _ ≤ ∑ _A ∈ T, Real.exp (-u) := by
      apply sum_le_sum
      intro A _
      rw [← avg_indicator_mass]
      simpa [W] using score_tail hr A a lam u
    _ = _ := by simp

open Classical in
/-- Exact clipped-tilt reduction (still conditional on the manuscript's
uniform one-colour tail). -/
theorem finiteHelly_clippedFailureFromTail {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (hn : 0 < n) (hr : 2 ≤ r)
    (ht : (t:ℝ) ≤ Vale.Companion.mean n r) (hJ : 2 ≤ Vale.Companion.rate n r t)
    (K : ℝ) (hK : 1 ≤ K) :
    let J := Vale.Companion.rate n r t
    let Q := Vale.Companion.Q n r t
    let lam := if t=0 then Real.log Q else min (Real.log (((n:ℝ)-t)/(((r:ℝ)-1)*t))) (Real.log Q)
    (∀ a : Fin r, ∀ u : ℝ, 0 ≤ u → u ≤ J →
      avg (fun w : Fin n → Fin r => if ∃ X ∈ unionTraces P h, u ≤ score X a w lam then 1 else 0)
          ≤ K*Real.exp (-u)) →
    mass (windowBad E r t n P) ≤
      ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h * K^h * Real.exp (32+(h:ℝ)-J) := by
  dsimp only
  intro tail
  have clip := natural_rate_clipping hn hr ht hJ
  dsimp only at clip
  exact finiteHelly_failureFromScoreTail E helly P (by omega) _ _ _ clip.1
    (eta_bounds (by exact_mod_cast hr) clip.1).1 (by linarith) hK clip.2.2.1 tail

/-- Unconditional clipped-rate upper failure bound with an explicit
TRACE COUNT loss. This is not Theorem 10's uniform poly(Q) bound. -/
theorem finiteHelly_clippedFailure_traceCount {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {h n r t : ℕ} (E : Set V) (helly : RestrictedHelly E h)
    (P : Fin n → ↥E) (hn : 0 < n) (hr : 2 ≤ r)
    (ht : (t:ℝ) ≤ Vale.Companion.mean n r) (hJ : 2 ≤ Vale.Companion.rate n r t) :
    let J := Vale.Companion.rate n r t
    mass (windowBad E r t n P) ≤
      ((1+r*(⌊J⌋₊+1):ℕ):ℝ)^h * ((unionTraces P h).card:ℝ)^h * Real.exp (32+(h:ℝ)-J) := by
  have hK : (1:ℝ) ≤ (unionTraces P h).card := by
    exact_mod_cast card_pos.mpr ⟨∅,empty_mem_unionTraces P h⟩
  apply finiteHelly_clippedFailureFromTail E helly P hn hr ht hJ _ hK
  intro a u _ _
  exact crude_score_tail (by omega) _ a _ u

end Vale.CompanionUpper
