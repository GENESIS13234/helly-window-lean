import RecursiveSplit

namespace Vale.CompanionSmall
open Finset
open scoped Classical
noncomputable section

/-- A partition into exact m-label colour classes, with a summable
discrepancy reserve depending on the current number of colours. -/
def ColorPartition {d n : ℕ} (K : ℝ) (m r : ℕ)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (S : Finset (Fin n)) (C : Fin r → Finset (Fin n)) : Prop :=
    (∀ a,C a⊆S) ∧
    (∀ a,(C a).card=m) ∧
    (∀ a b,a≠b→Disjoint (C a) (C b)) ∧
    (∀ j∈S, ∃ a,j∈C a) ∧
    ∀ g b a, |(((C a)∩Trace P g b).card:ℝ)-((S∩Trace P g b).card:ℝ)/(r:ℝ)|
      ≤ (30*(K+1))*Real.rpow (m:ℝ) (Vale.Companion.alpha d)*ColorReserve r

theorem transfer_child {d n m r q : ℕ} {K:ℝ}
    (hd:2≤d) (hK:0≤K) (hr:0<r) (hq:0<q)
    (ql:r≤3*q) (qu:3*q≤2*r)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (S B : Finset (Fin n)) (C:Fin q→Finset (Fin n))
    (part : ColorPartition K m q P B C)
    (disc : ∀ g b,
      |((B∩Trace P g b).card:ℝ)-((q:ℝ)/r)*((S∩Trace P g b).card:ℝ)|
        ≤ 2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) (Vale.Companion.alpha d)) :
    ∀ g b a, |((C a∩Trace P g b).card:ℝ)-((S∩Trace P g b).card:ℝ)/(r:ℝ)|
      ≤ (30*(K+1))*Real.rpow (m:ℝ) (Vale.Companion.alpha d)*ColorReserve r := by
  intro g b a
  let T := Trace P g b
  let X : ℝ := (C a∩T).card
  let Y : ℝ := (B∩T).card
  let Z : ℝ := (S∩T).card
  let E := 2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) (Vale.Companion.alpha d)
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have rr : 0<(r:ℝ) := by exact_mod_cast hr
  have hY : |Y/(q:ℝ)-Z/(r:ℝ)|≤E/(q:ℝ) := by
    rw [show Y/(q:ℝ)-Z/(r:ℝ)=(Y-(q:ℝ)/r*Z)/q by field_simp,
      abs_div,abs_of_pos qr]
    exact div_le_div_of_nonneg_right (disc g b) qr.le
  change |X-Z/(r:ℝ)|≤_
  rw [show X-Z/(r:ℝ)=(X-Y/(q:ℝ))+(Y/(q:ℝ)-Z/(r:ℝ)) by ring]
  calc
    _ ≤ |X-Y/(q:ℝ)|+|Y/(q:ℝ)-Z/(r:ℝ)| := abs_add_le _ _
    _ ≤ (30*(K+1))*Real.rpow (m:ℝ) (Vale.Companion.alpha d)*ColorReserve q + E/(q:ℝ) :=
      add_le_add (part.2.2.2.2 g b a) hY
    _ ≤ _ := reserve_bound hd hK hr hq ql qu

/-- Strong induction on number of colours with exact balanced sizes in
each child, and no padding to a power of two. -/
theorem balanced_color_partition {d n m : ℕ} {K:ℝ} (hd:2≤d) (hK:0≤K)
    (oracle : FullColorOracle d K) (hm:0<m)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d))) :
    ∀ r : ℕ, 0<r→∀ S : Finset (Fin n), S.card=r*m→
      ∃ C : Fin r → Finset (Fin n), ColorPartition K m r P S C := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr S hS
    by_cases one : r=1
    · subst r
      refine ⟨fun _=>S,fun _=>Subset.rfl,fun _=>by simpa using hS,?_,?_,?_⟩
      · intro a b ne
        exact (ne (Subsingleton.elim _ _)).elim
      · intro j hj
        exact ⟨0,hj⟩
      · intro g b a
        simp [ColorReserve]
    have r2 : 2≤r := by omega
    let q := r/2
    let p := r-q
    have halves := balanced_halves r r2
    obtain ⟨⟨qp,ql,pp,pl⟩,qlo,qhi,plo,phi⟩ := halves
    have add : q+p=r := by dsimp [q,p]; omega
    have hk : q*m≤S.card := by rw [hS]; exact Nat.mul_le_mul_right m ql.le
    have sz : 0<S.card := by rw [hS]; positivity
    obtain ⟨B,hB,bc,bdisc⟩ := split_within hd hK oracle P S sz hk
    let D := S\B
    have dc : D.card=p*m := by
      rw [show D=S\B by rfl,card_sdiff_of_subset hB,hS,bc,←Nat.sub_mul]
    have ds : D⊆S := sdiff_subset
    obtain ⟨L,hl⟩ := ih q ql qp B bc
    obtain ⟨U,hu⟩ := ih p pl pp D dc
    let Cst := 2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) (Vale.Companion.alpha d)
    have normQ : ((q*m:ℕ):ℝ)/(S.card:ℝ)=(q:ℝ)/r := by
      rw [hS]
      push_cast
      field_simp
    have bd : ∀ g b, |((B∩Trace P g b).card:ℝ)-((q:ℝ)/r)*((S∩Trace P g b).card:ℝ)|≤Cst := by
      intro g b
      have h := bdisc g b
      rw [normQ,hS] at h
      exact h
    have dd : ∀ g b, |((D∩Trace P g b).card:ℝ)-((p:ℝ)/r)*((S∩Trace P g b).card:ℝ)|≤Cst := by
      intro g b
      let T := Trace P g b
      let X : ℝ := (B∩T).card
      let Y : ℝ := (D∩T).card
      let Z : ℝ := (S∩T).card
      have eq : X+Y=Z := complementary_counts B S T hB
      have aeq : (q:ℝ)+(p:ℝ)=r := by exact_mod_cast add
      have rr : (r:ℝ)≠0 := by positivity
      have ratios : (q:ℝ)/r+(p:ℝ)/r=1 := by rw [←add_div,aeq,div_self rr]
      have rearr : Y-(p:ℝ)/r*Z=-(X-(q:ℝ)/r*Z) := by
        have h := congrArg (fun z:ℝ=>z*Z) ratios
        linarith only [eq,h]
      change |Y-(p:ℝ)/r*Z|≤Cst
      rw [rearr,abs_neg]
      exact bd g b
    have ld := transfer_child hd hK hr qp qlo qhi P S B L hl bd
    have ud := transfer_child hd hK hr pp plo phi P S D U hu dd
    let e : Fin r ≃ (Fin q ⊕ Fin p) :=
      (Fintype.equivFinOfCardEq (by simp [add])).symm
    let C (a:Fin r) : Finset (Fin n) := Sum.elim L U (e a)
    have cL (a:Fin q) : C (e.symm (Sum.inl a)) = L a := by simp [C]
    have cU (a:Fin p) : C (e.symm (Sum.inr a)) = U a := by simp [C]
    have cross (a:Fin q) (b:Fin p) : Disjoint (L a) (U b) := by
      rw [disjoint_left]
      intro j hj hk
      exact (mem_sdiff.mp (hu.1 b hk)).2 (hl.1 a hj)
    refine ⟨C,?_,?_,?_,?_,?_⟩
    · intro a
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      cases a with
      | inl a => rw [cL]; exact (hl.1 a).trans hB
      | inr a => rw [cU]; exact (hu.1 a).trans ds
    · intro a
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      cases a with
      | inl a => rw [cL]; exact hl.2.1 a
      | inr a => rw [cU]; exact hu.2.1 a
    · intro a b neq
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      obtain ⟨b,rfl⟩ := e.symm.surjective b
      cases a with
      | inl a =>
        cases b with
        | inl b => rw [cL,cL]; exact hl.2.2.1 a b (fun h=>neq (by rw [h]))
        | inr b => rw [cL,cU]; exact cross a b
      | inr a =>
        cases b with
        | inl b => rw [cU,cL]; exact (cross b a).symm
        | inr b => rw [cU,cU]; exact hu.2.2.1 a b (fun h=>neq (by rw [h]))
    · intro j hj
      by_cases hjb : j∈B
      · obtain ⟨a,ha⟩ := hl.2.2.2.1 j hjb
        exact ⟨e.symm (Sum.inl a),by rwa [cL]⟩
      · obtain ⟨a,ha⟩ := hu.2.2.2.1 j (mem_sdiff.mpr ⟨hj,hjb⟩)
        exact ⟨e.symm (Sum.inr a),by rwa [cU]⟩
    · intro g b a
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      cases a with
      | inl a => rw [cL]; exact ld g b a
      | inr a => rw [cU]; exact ud g b a

/-- Extract an actual colour function from the disjoint classes. -/
theorem full_to_multicolour {d : ℕ} {K : ℝ} (hd:2≤d) (hK : 0≤K)
    (oracle : FullColorOracle d K) :
    UniformMulticolourDiscrepancy d (30*(K+1)) := by
  classical
  intro m r hm hr P
  obtain ⟨C,h⟩ := balanced_color_partition hd hK oracle hm P r (by omega) univ (by simp)
  have pick (j:Fin (r*m)) : ∃ a,j∈C a := h.2.2.2.1 j (mem_univ _)
  let w (j : Fin (r*m)) : Fin r := (pick j).choose
  have hw (j : Fin (r*m)) : j∈C (w j) := (pick j).choose_spec
  have eq (j : Fin (r*m)) (a:Fin r) : w j=a ↔ j∈C a := by
    constructor
    · intro he; exact he ▸ hw j
    · intro hj
      by_contra hn
      exact (disjoint_left.mp (h.2.2.1 _ _ hn)) (hw j) hj
  refine ⟨w,?_⟩
  intro g b a
  have key : (univ.filter (fun j=>w j=a ∧ b≤g (P j).val))=C a∩Trace P g b := by
    ext j; simp [eq,Trace]
  rw [key]
  have bd := h.2.2.2.2 g b a
  rw [univ_inter] at bd
  exact bd.trans (by
    have c : ColorReserve r≤1 := by
      unfold ColorReserve
      exact sub_le_self _ (by positivity)
    have nn : 0≤30*(K+1)*Real.rpow (m:ℝ) (Vale.Companion.alpha d) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left c nn))

theorem partial_to_multicolour {d : ℕ} {H : ℝ} (hd : 2≤d) (hp : 0<H)
    (oracle : PartialColorOracle d H) :
    ∃ K:ℝ, 0<K ∧ UniformMulticolourDiscrepancy d K := by
  obtain ⟨K,hK,h⟩ := partial_to_full hd hp oracle
  exact ⟨30*(K+1),by positivity,full_to_multicolour hd hK.le h⟩

end
end Vale.CompanionSmall
