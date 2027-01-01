import Vale.Node
import Vale.Bucket
import Vale.Traffic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Construction of the dyadic forest. Coordinates and masses use unnormalised
label counts. A frontier is a finite set of nonempty nodes; empty child cells
are never scheduled or counted. -/

namespace Vale.WindowForest
noncomputable section
open Finset

abbrev Test (h N : ℕ) := Fin h × Finset (Fin N)
abbrev Trace (M h N : ℕ) := Fin M → Fin h → Finset (Fin N)
abbrev Hits {M h N : ℕ} (T : Trace M h N) (a : Fin M) (z : Test h N) :=
  z.2 ⊆ T a z.1

structure Node {M h N : ℕ} (T : Trace M h N) (b : Fin h → ℝ) where
  rows : Finset (Fin M)
  nonempty : rows.Nonempty
  core : Fin h → Finset (Fin N)
  w : ℝ
  positive : 0 < w
  apart : ∀ i j, i ≠ j → Disjoint (core i) (core j)
  inner : ∀ a ∈ rows, ∀ i, core i ⊆ T a i
  low : ∀ i, b i - w ≤ ((core i).card : ℝ)

namespace Node
variable {M h N : ℕ} {T : Trace M h N} {b : Fin h → ℝ}

def Below (p q : Node T b) : Prop :=
  p.rows ⊆ q.rows ∧ (∀ i, q.core i ⊆ p.core i) ∧ p.w ≤ q.w

theorem below_refl (p : Node T b) : Below p p := ⟨Subset.rfl,fun _ => Subset.rfl,le_rfl⟩
theorem Below.trans {p q r : Node T b} (a : Below p q) (b : Below q r) : Below p r :=
  ⟨a.1.trans b.1,fun i => (b.2.1 i).trans (a.2.1 i),a.2.2.trans b.2.2⟩

def Far (K : ℝ) (p q : Node T b) : Prop :=
  ∃ i, K * max p.w q.w <
    ((p.core i \ q.core i).card : ℝ) + ((q.core i \ p.core i).card : ℝ)

def Permanent (K : ℝ) (p q : Node T b) : Prop :=
  ∀ x y, Below x p → Below y q → Far K x y

theorem Permanent.mono {K : ℝ} {p q p' q' : Node T b} (s : Permanent K p q)
    (u : Below p' p) (v : Below q' q) : Permanent K p' q' :=
  fun _ _ a c => s _ _ (a.trans u) (c.trans v)

theorem Permanent.symm {K : ℝ} {p q : Node T b} (s : Permanent K p q) : Permanent K q p := by
  intro x y u v
  obtain ⟨i,hi⟩ := s y x v u
  exact ⟨i,by simpa only [max_comm y.w x.w,add_comm] using hi⟩

end Node

/-- Numerical parameters of the local construction. The family, labels and
accuracy do not occur in this type. -/
structure Params (n : ℕ) where
  L : ℕ
  D : ℝ
  K : ℝ
  A : ℝ
  Q : ℝ
  largeL : (n+1)*n^n+(n+1) ≤ L
  dpos : 0 < D
  kpos : 0 ≤ K
  apos : 2 < A
  qpos : 0 < Q
  qone : 1 ≤ Q
  pay : 3 * ((n : ℝ) + 2 * (n : ℝ)^2) ≤ D
  largeA : 4 + (K+2)*D < A
  largeQ : 8 * ((n : ℝ)+1) * D * A^((L^(n+1))^2) < Q
  largeK : 4*(2*((n:ℝ)+1)*n+16*((n:ℝ)+1)) ≤ K

section Geometry
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {M n N J : ℕ}
variable (E : Set V) (H : Fin M → Fin (n+1) → V → Prop)
variable (hd : Module.finrank ℝ V < n+1)
variable (aff : ∀ a i, ∃ (g : Module.Dual ℝ V) (u : ℝ), ∀ x ∈ E, H a i x ↔ u < g x)
variable (covers : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
variable (extract : ∀ B : Fin M → Fin (n+1) → Prop,
  (∀ x ∈ E, ∃ a i, B a i ∧ H a i x) →
  ∃ f : Fin (n+1) → Fin M, (∀ i, B (f i) i) ∧ ∀ x ∈ E, ∃ i, H (f i) i x)
variable (P : Fin N → V) (pos : ∀ x, P x ∈ E)
variable (T : Trace M (n+1) N) (tr : ∀ a i x, x ∈ T a i ↔ H a i (P x))
variable (b : Fin (n+1) → ℝ) (total : ∑ j, b j = (N:ℝ))
variable (cfg : Params n)
variable (one : 1 ≤ J)
variable (approx : ∀ U : Finset (Fin N), U.Nonempty →
  ∃ lib : Finset (Finset (Fin N)), lib.card ≤ J ∧ ∀ a i, ∃ X ∈ lib,
    X ⊆ T a i ∩ U ∧
    2*((n:ℝ)+1)*cfg.Q*(((T a i ∩ U).card:ℝ)-X.card) ≤ U.card)

include hd aff covers extract pos tr total one approx

/-- Produces the actual children of an occupied node, including the stronger
permanent separation needed for *all* future frontiers. No forest hypotheses. -/
theorem children (p : Node T b) :
    ∃ (tests : Finset (Test (n+1) N)) (kids : Finset (Node T b)),
      tests.card ≤ (n+1)*J ∧
      (∀ z ∈ tests, b z.1 + p.w/cfg.Q/2 ≤ (z.2.card:ℝ)) ∧
      kids.card ≤ cfg.L^(n+1) ∧
      (∀ q ∈ kids, q.Below p ∧
        (4*((n:ℝ)+1)*cfg.D/cfg.Q)*p.w ≤ q.w ∧ q.w < p.w/2) ∧
      (∀ q ∈ kids, ∀ r ∈ kids, q ≠ r → q.Permanent cfg.K r) ∧
      ∀ a ∈ p.rows, (∃ z ∈ tests, Hits T a z) ∨ ∃ q ∈ kids, a ∈ q.rows := by
  classical
  let δ := p.w/cfg.Q
  have dpos : 0 < δ := div_pos p.positive cfg.qpos
  have hw : cfg.Q*δ=p.w := by dsimp [δ]; field_simp [ne_of_gt cfg.qpos]
  obtain ⟨tests,card,mass,light⟩ := heavyMenu (fun a : ↥p.rows => T a.val)
    p.core b p.w cfg.Q δ cfg.qpos hw total p.apart p.low
    (fun a => p.inner a.val a.property) one (fun U hU => by
      obtain ⟨lib,hc,hg⟩ := approx U hU
      exact ⟨lib,hc,fun a => hg a.val⟩)
  let live := {a : ↥p.rows // ∀ z ∈ tests, ¬ Hits T a.val z}
  let e := (Fintype.equivFin live).symm
  let idx (a : Fin (Fintype.card live)) := (e a).val.val
  let G (a i) := p.core i ∪ (T (idx a) i ∩ (univ \ univ.biUnion p.core))
  have eff (a i x) :
      x ∈ G a i ↔ x ∈ p.core i ∨ (H (idx a) i (P x) ∧ ∀ j, x ∉ p.core j) := by
    simp only [G,mem_union,mem_inter,mem_sdiff,mem_univ,true_and,tr,mem_biUnion,not_exists]
  have bound (a i) : ((G a i).card:ℝ) ≤ b i + δ := light (e a).val (e a).property i
  obtain ⟨j,key,C,hj⟩ := lightSplit E (fun a => H (idx a)) hd (fun a => aff (idx a))
    (fun a => covers (idx a)) (restrictExtraction E H extract idx) P pos p.core
    p.apart (fun a i x hx => (tr _ _ _).mp (p.inner _ (e a).val.property i hx))
    G eff b total cfg.A cfg.D cfg.Q δ p.w cfg.apos cfg.dpos cfg.pay cfg.largeQ
    dpos hw cfg.largeL bound
  let s := cfg.A^j*(4*((n:ℝ)+1)*δ)
  change _ ∧ δ ≤ s ∧ _ ∧ cfg.D*s < p.w/2 ∧ _ at hj
  obtain ⟨_,ds,rat,half,apart,grow,subG,cap,low,_,far⟩ := hj
  let keys := univ.image key
  let group (k : ↥keys) := (univ.filter fun a => key a = k.val).image idx
  have occ (k : ↥keys) : ∃ a, key a=k.val := by
    obtain ⟨a,_,ha⟩ := mem_image.mp k.property
    exact ⟨a,ha⟩
  have memgroup (k : ↥keys) (a) (ha : key a=k.val) : idx a ∈ group k :=
    mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have decode (k : ↥keys) (a) (ha : a ∈ group k) : ∃ x, key x=k.val ∧ idx x=a := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp ha
    exact ⟨x,(mem_filter.mp hx).2,eq⟩
  have los (k : ↥keys) (i) : b i - cfg.D*s ≤ ((C k.val i).card:ℝ) := by
    obtain ⟨a,ha⟩ := occ k
    simpa only [ha] using low a i
  let kid (k : ↥keys) : Node T b := {
    rows := group k
    nonempty := ⟨_,memgroup k _ (occ k).choose_spec⟩
    core := C k.val
    w := cfg.D*s
    positive := mul_pos cfg.dpos (dpos.trans_le ds)
    apart := apart k.val
    inner := by
      intro a ha i x hx
      obtain ⟨u,hu,rfl⟩ := decode k a ha
      exact (tr _ _ _).mpr (cap u i x (hu.symm ▸ hx))
    low := los k }
  let kids := univ.image kid
  have kr (k : ↥keys) : (kid k).Below p := by
    refine ⟨?_,grow k.val,by dsimp [kid]; linarith only [half,p.positive]⟩
    intro a ha
    obtain ⟨u,_,rfl⟩ := decode k a ha
    exact (e u).val.property
  have xsub (x : Node T b) (hxp : x.Below p) (a) (ha : idx a ∈ x.rows) :
      ∀ i, x.core i ⊆ G a i :=
    descendantInside p.core x.core (G a) (fun i l => H (idx a) i (P l)) (eff a)
      hxp.2.1 x.apart (fun i l hl => (tr _ _ _).mp (x.inner _ ha i hl))
  refine ⟨tests,kids,card,mass,?_,?_,?_,?_⟩
  · calc
      kids.card ≤ Fintype.card ↥keys := by simpa [kids] using (card_image_le (s:=univ) (f:=kid))
      _ ≤ cfg.L^(n+1) := by simpa using keys.card_le_univ
  · intro q hq
    obtain ⟨k,_,rfl⟩ := mem_image.mp hq
    refine ⟨kr k,?_,half⟩
    change _ ≤ cfg.D*s
    calc
      _ = (4*((n:ℝ)+1)*cfg.D*p.w)/cfg.Q := by ring
      _ ≤ _ := (div_le_iff₀ cfg.qpos).mpr (by simpa only [mul_comm cfg.Q _] using rat)
  · intro q hq r hr ne
    obtain ⟨k,_,rfl⟩ := mem_image.mp hq
    obtain ⟨l,_,rfl⟩ := mem_image.mp hr
    intro x y hx hy
    obtain ⟨a,ha⟩ := x.nonempty
    obtain ⟨v,hv⟩ := y.nonempty
    obtain ⟨i,hi,rfl⟩ := decode k a (hx.1 ha)
    obtain ⟨u,hu,rfl⟩ := decode l v (hy.1 hv)
    have diff : key i ≠ key u := fun eq => ne (congrArg kid (Subtype.ext (hi.symm.trans (eq.trans hu))))
    exact descendantSeparation (G i) (G u) (C k.val) (C l.val) x.core y.core b
      δ s cfg.D cfg.K cfg.A x.w y.w (dpos.trans_le ds) ds cfg.kpos cfg.largeA hx.2.2 hy.2.2
      hx.2.1 hy.2.1 (xsub x (hx.trans (kr k)) i ha) (xsub y (hy.trans (kr l)) u hv)
      (los k) (los l) (bound i) (bound u) (far i u diff)
  · intro a ha
    by_cases hit : ∃ z ∈ tests, Hits T a z
    · exact .inl hit
    let v : live := ⟨⟨a,ha⟩,fun z hz hh => hit ⟨z,hz,hh⟩⟩
    let x := e.symm v
    let k : ↥keys := ⟨key x,mem_image_of_mem key (mem_univ _)⟩
    exact .inr ⟨kid k,mem_image_of_mem kid (mem_univ _),
      (show idx x=a by simp [idx,x,v]) ▸ memgroup k x rfl⟩

end Geometry

section Elimination
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {M n N J : ℕ}

theorem prune (E : Set V) (H : Fin M → Fin (n+1) → V → Prop)
    (hd : Module.finrank ℝ V < n+1)
    (aff : ∀ a i, ∃ (g : Module.Dual ℝ V) (u : ℝ), ∀ x ∈ E, H a i x ↔ u < g x)
    (covers : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (P : Fin N → V) (pos : ∀ x, P x ∈ E)
    (T : Trace M (n+1) N) (tr : ∀ a i x, x ∈ T a i ↔ H a i (P x))
    (b : Fin (n+1) → ℝ) (total : ∑ i,b i=(N:ℝ)) (cfg : Params n)
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ J ∧ ∀ a i, ∃ X ∈ lib,
      X ⊆ T a i ∩ U ∧ 2*((n:ℝ)+1)*cfg.Q*(((T a i ∩ U).card:ℝ)-X.card) ≤ U.card)
    (hne : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1))
    (B₀ : Fin (n+1) → Finset (Fin N)) (γ : ℝ) (nonneg : 0 ≤ γ)
    (margin : ∀ j, (2*(n:ℝ)+1)*γ < b j)
    (upper : ∀ a j, ((T a j).card:ℝ) ≤ b j+γ)
    (inner : ∀ a j, B₀ j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B₀ j).card:ℝ) ≤ γ)
    (S : Finset (Node T b)) (u : ℝ) (upos : 0<u)
    (bucket : ∀ p ∈ S, u < p.w ∧ p.w ≤ 2*u)
    (far : ∀ p ∈ S, ∀ q ∈ S, p≠q → p.Permanent cfg.K q) :
    ∃ Y ⊆ S, ∃ tests : Finset (Test (n+1) N), Y.card ≤ cfg.L^(n+1) ∧
      tests.card ≤ S.card*(cfg.L^(n+1)*((n+1)*J)) ∧
      (∀ z ∈ tests, b z.1 + 2*u ≤ (z.2.card:ℝ)) ∧
      ∀ p ∈ S, p ∉ Y → ∀ a ∈ p.rows, ∃ z ∈ tests, Hits T a z := by
  classical
  let e := (Fintype.equivFinOfCardEq (α:=↥S) (Fintype.card_coe S)).symm
  let node (i : Fin S.card) := (e i).val
  have node_mem i : node i ∈ S := (e i).property
  let W := 2*u
  let R := (2*((n:ℝ)+1)*n+16*((n:ℝ)+1))*W
  have sep : 2*((n:ℝ)+1)*(n*W) + 4*(4*((n:ℝ)+1)*W) ≤ R := by dsimp [R]; ring_nf; rfl
  obtain ⟨Y,tests,ys,ts,hm,det⟩ := hellyBucket E H hd aff covers P pos T tr cfg.largeL
    (fun i => (node i).core) (fun i a => a ∈ (node i).rows) b W (by dsimp [W]; positivity)
    total (fun i => (node i).apart)
    (fun i j => (sub_le_sub_left (bucket _ (node_mem i)).2 _).trans ((node i).low j))
    (fun i a ha => (node i).inner a ha) R sep (fun i j ne => by
      have nn : node i ≠ node j := fun eq => ne (e.injective (Subtype.ext eq))
      obtain ⟨t,ht⟩ := far _ (node_mem i) _ (node_mem j) nn
        _ _ ((node i).below_refl) ((node j).below_refl)
      refine ⟨t,lt_of_le_of_lt ?_ ht⟩
      calc
        2*R = (4*(2*((n:ℝ)+1)*n+16*((n:ℝ)+1)))*u := by dsimp [R,W]; ring
        _ ≤ cfg.K*u := mul_le_mul_of_nonneg_right cfg.largeK upos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left ((bucket _ (node_mem i)).1.le.trans (le_max_left _ _)) cfg.kpos)
    (fun U hU => by
      obtain ⟨lib,hc,hg⟩ := approx U hU
      refine ⟨lib,hc,fun a j => ?_⟩
      obtain ⟨X,hX,hsub,he⟩ := hg a j
      refine ⟨X,hX,hsub,le_trans ?_ he⟩
      have hsub' : (X.card:ℝ) ≤ (T a j ∩ U).card := Nat.cast_le.mpr (card_le_card hsub)
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsub')
      exact le_mul_of_one_le_right (by positivity) cfg.qone)
    hne helly B₀ γ nonneg margin upper inner loss
  refine ⟨Y.image node,?_,tests,card_image_le.trans ys,?_,hm,?_⟩
  · exact fun p hp => by obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact node_mem i
  · exact ts.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · intro p hp hn a ha
    let i := e.symm ⟨p,hp⟩
    have eq : node i = p := by simp [node,i]
    exact det i (fun hi => hn (eq ▸ mem_image_of_mem node hi)) a (eq.symm ▸ ha)
end Elimination


/-! A queue bound which replaces an explicit enumeration of ancestors.
At height d, the nodes already generated below level t have had at most
(t + lag - d) possible parent buckets. One bucket contributes at most gen
children in total, even when the queue spans many different scales. -/
section Queue
open scoped Classical
variable {M n N J : ℕ} {T : Trace M (n+1) N} {b : Fin (n+1) → ℝ}

private def slice (S : Finset (Node T b)) (u : ℝ) := S.filter fun p => p.w ≤ u

private theorem frontierCard {S : Finset (Node T b)} {ep : ℝ} {d lag gen : ℕ}
    (top : ∀ p ∈ S, p.w ≤ 2^d*ep)
    (counts : ∀ t : ℕ, (slice S (2^t*ep)).card ≤ 1+(t+lag-d)*gen) :
    S.card ≤ 1+lag*gen := by
  have eq : slice S (2^d*ep) = S := filter_true_of_mem top
  simpa only [eq,Nat.add_sub_cancel_left] using counts d

private theorem updateCounts {S R C : Finset (Node T b)} {ep c : ℝ} {d lag gen : ℕ}
    (epos : 0<ep) (cp : 0<c) (cut : 1≤2^lag*c)
    (old : ∀ t:ℕ, (slice S (2^t*ep)).card ≤ 1+(t+lag-(d+1))*gen)
    (rs : R ⊆ S) (nc : C.card ≤ gen)
    (lower : ∀ p ∈ C, c*(2^d*ep)<p.w) :
    ∀ t:ℕ, (slice (R∪C) (2^t*ep)).card ≤ 1+(t+lag-d)*gen := by
  classical
  intro t
  have subset : slice (R∪C) (2^t*ep) ⊆ slice S (2^t*ep) ∪ slice C (2^t*ep) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    rcases mem_union.mp hp with hr|hc
    · exact mem_union_left _ (mem_filter.mpr ⟨rs hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,h⟩)
  have bd := (card_le_card subset).trans (card_union_le _ _)
  by_cases has : (slice C (2^t*ep)).Nonempty
  · obtain ⟨p,hp⟩ := has
    obtain ⟨hc,hw⟩ := mem_filter.mp hp
    have dlt : d < t+lag := by
      by_contra! h
      have pw := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) h
      have mono := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right pw epos.le) cp.le
      have first := le_mul_of_one_le_left (show 0 ≤ 2^t*ep by positivity) cut
      rw [pow_add] at mono
      nlinarith only [first,mono,(lower p hc).trans_le hw]
    have succ : t+lag-d = (t+lag-(d+1))+1 := by omega
    rw [succ,Nat.add_mul,Nat.one_mul]
    have lim := ((card_filter_le _ _).trans nc : (slice C (2^t*ep)).card ≤ gen)
    exact (bd.trans (Nat.add_le_add (old t) lim)).trans (by omega)
  · have empty : slice C (2^t*ep)=∅ := not_nonempty_iff_eq_empty.mp has
    simp only [empty,card_empty,Nat.add_zero] at bd
    exact bd.trans ((old t).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_succ d) _)) _))

private theorem mergedApart {S R Y : Finset (Node T b)} {kids : Node T b → Finset (Node T b)}
    {K : ℝ} (outer : ∀ p ∈ S, ∀ q ∈ S, p≠q → p.Permanent K q)
    (rs : R ⊆ S) (ys : Y ⊆ S) (ny : ∀ p ∈ R, p ∉ Y)
    (nested : ∀ p ∈ Y, ∀ q ∈ kids p, q.Below p)
    (inner : ∀ p ∈ Y, ∀ q ∈ kids p, ∀ r ∈ kids p, q≠r → q.Permanent K r) :
    ∀ p ∈ R ∪ Y.biUnion kids, ∀ q ∈ R ∪ Y.biUnion kids, p≠q → p.Permanent K q := by
  classical
  intro p hp q hq ne
  rcases mem_union.mp hp with hr|hc <;> rcases mem_union.mp hq with hs|hd
  · exact outer p (rs hr) q (rs hs) ne
  · obtain ⟨u,hu,hq⟩ := mem_biUnion.mp hd
    exact (outer p (rs hr) u (ys hu) (fun eq => ny p hr (eq ▸ hu))).mono
      p.below_refl (nested _ hu _ hq)
  · obtain ⟨v,hv,hp⟩ := mem_biUnion.mp hc
    exact (outer v (ys hv) q (rs hs) (fun eq => ny q hs (eq ▸ hv))).mono
      (nested _ hv _ hp) q.below_refl
  · obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hc
    obtain ⟨v,hv,hq⟩ := mem_biUnion.mp hd
    by_cases eq : u=v
    · subst v
      exact inner _ hu _ hp _ hq ne
    · exact (outer u (ys hu) v (ys hv) eq).mono (nested _ hu _ hp) (nested _ hv _ hq)

private theorem existsLag {n : ℕ} (cfg : Params n) :
    ∃ j:ℕ,1≤(2:ℝ)^j*(4*((n:ℝ)+1)*cfg.D/cfg.Q) := by
  let c := 4*((n:ℝ)+1)*cfg.D/cfg.Q
  have hc : 0<c := by dsimp [c]; exact div_pos (by have := cfg.dpos; positivity) cfg.qpos
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/c) (show (1:ℝ)<2 by norm_num)
  exact ⟨j,(div_le_iff₀ hc).mp hj.le⟩

noncomputable def lag {n : ℕ} (cfg : Params n) : ℕ := Nat.find (existsLag cfg)

private theorem lag_ok {n : ℕ} (cfg : Params n) :
    1 ≤ 2^(lag cfg)*(4*((n:ℝ)+1)*cfg.D/cfg.Q) := Nat.find_spec (existsLag cfg)

noncomputable def bound (n : ℕ) (cfg : Params n) (J : ℕ) : ℕ :=
  let k := cfg.L^(n+1)
  let slots := 1+lag cfg*(k*k)
  slots + slots*(k*((n+1)*J)) + k*((n+1)*J)

private theorem finish (cfg : Params n) (ep : ℝ) (epos : 0<ep)
    (split : ∀ p : Node T b,
      ∃ (tests : Finset (Test (n+1) N)) (kids : Finset (Node T b)),
      tests.card ≤ (n+1)*J ∧ (∀ z ∈ tests,b z.1+p.w/cfg.Q/2 ≤ (z.2.card:ℝ)) ∧
      kids.card ≤ cfg.L^(n+1) ∧
      (∀ q ∈ kids,q.Below p ∧ (4*((n:ℝ)+1)*cfg.D/cfg.Q)*p.w ≤ q.w ∧ q.w < p.w/2) ∧
      (∀ q ∈ kids, ∀ r ∈ kids,q≠r → q.Permanent cfg.K r) ∧
      ∀ a ∈ p.rows,(∃ z ∈ tests,Hits T a z) ∨ ∃ q ∈ kids,a ∈ q.rows)
    (pr : ∀ (S : Finset (Node T b)) (u : ℝ),0<u →
      (∀ p ∈ S,u<p.w ∧ p.w ≤ 2*u) →
      (∀ p ∈ S, ∀ q ∈ S,p≠q → p.Permanent cfg.K q) →
      ∃ Y ⊆ S, ∃ tests : Finset (Test (n+1) N),Y.card ≤ cfg.L^(n+1) ∧
      tests.card ≤ S.card*(cfg.L^(n+1)*((n+1)*J)) ∧
      (∀ z ∈ tests,b z.1+2*u ≤ (z.2.card:ℝ)) ∧
      ∀ p ∈ S,p ∉ Y → ∀ a ∈ p.rows,∃ z ∈ tests,Hits T a z)
    (d : ℕ) (S : Finset (Node T b))
    (top : ∀ p ∈ S,p.w ≤ 2^d*ep)
    (counts : ∀ t:ℕ,(slice S (2^t*ep)).card ≤ 1+(t+lag cfg-d)*(cfg.L^(n+1)*cfg.L^(n+1)))
    (sep : ∀ p ∈ S, ∀ q ∈ S,p≠q → p.Permanent cfg.K q) :
    ∃ (final : Finset (Test (n+1) N)) (menus : ℕ → Finset (Test (n+1) N)),
      final.card ≤ bound n cfg J ∧ (∀ j,(menus j).card ≤ bound n cfg J) ∧
      (∀ z ∈ final,b z.1-ep ≤ (z.2.card:ℝ)) ∧
      (∀ j z,z ∈ menus j → b z.1 + (2^j*ep)/cfg.Q/2 ≤ (z.2.card:ℝ)) ∧
      ∀ p ∈ S, ∀ a ∈ p.rows,(∃ z ∈ final,Hits T a z) ∨
        ∃ j<d,∃ z ∈ menus j,Hits T a z := by
  classical
  let k := cfg.L^(n+1)
  let slots := 1+lag cfg*(k*k)
  let fees := k*((n+1)*J)
  have bb : bound n cfg J = slots + slots*fees + k*((n+1)*J) := rfl
  induction d generalizing S with
  | zero =>
    let tag (p : Node T b) : Test (n+1) N := (0,p.core 0)
    have cs := frontierCard top counts
    change S.card ≤ slots at cs
    refine ⟨S.image tag,fun _ => ∅,card_image_le.trans ?_,by simp,?_,by simp,?_⟩
    · rw [bb]; omega
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact (sub_le_sub_left (by simpa only [pow_zero,one_mul] using top p hp) _).trans (p.low 0)
    · exact fun p hp a ha => .inl ⟨tag p,mem_image_of_mem tag hp,p.inner a ha 0⟩
  | succ d ih =>
    let u : ℝ := 2^d*ep
    have up : 0<u := by dsimp [u]; positivity
    let activeSet := S.filter fun p => u<p.w
    let R := slice S u
    have sp : activeSet ⊆ S := filter_subset _ _
    have rs : R ⊆ S := filter_subset _ _
    have buck (p) (hp : p∈activeSet) : u<p.w ∧ p.w≤2*u := ⟨(mem_filter.mp hp).2,
      by calc p.w ≤ 2^(d+1)*ep := top p (sp hp)
              _ = 2*u := by dsimp [u]; rw [pow_succ]; ring⟩
    obtain ⟨Y,ys,elim,yc,ec,em,det⟩ := pr activeSet u up buck
      (fun p hp q hq => sep p (sp hp) q (sp hq))
    choose menu kids mc mm kc kr ka kh using split
    let C := Y.biUnion kids
    let fresh := elim ∪ Y.biUnion menu
    have kc' : C.card ≤ k*k :=
      (card_biUnion_le_card_mul Y kids k (fun p _ => kc p)).trans (Nat.mul_le_mul_right _ yc)
    have msize : (Y.biUnion menu).card ≤ k*((n+1)*J) :=
      (card_biUnion_le_card_mul Y menu _ (fun p _ => mc p)).trans (Nat.mul_le_mul_right _ yc)
    have old := frontierCard top counts
    change S.card ≤ slots at old
    have ecard : elim.card ≤ slots*fees := ec.trans (Nat.mul_le_mul_right _ ((card_le_card sp).trans old))
    have fs : fresh.card ≤ bound n cfg J := by
      have hh := card_union_le elim (Y.biUnion menu)
      change (elim∪Y.biUnion menu).card ≤ _
      rw [bb]; omega
    have active (p) (hp : p∈Y) := (buck p (ys hp)).1
    have upQ : u/cfg.Q ≤ u := div_le_self up.le cfg.qone
    have fm (z) (hz : z∈fresh) : b z.1+u/cfg.Q/2 ≤ (z.2.card:ℝ) := by
      rcases mem_union.mp hz with h|h
      · linarith only [up,upQ,em z h]
      · obtain ⟨p,hp,hm⟩ := mem_biUnion.mp h
        have le := div_le_div_of_nonneg_right (active p hp).le cfg.qpos.le
        linarith only [le,mm p z hm]
    let c := 4*((n:ℝ)+1)*cfg.D/cfg.Q
    have cp : 0<c := div_pos (by have := cfg.dpos; positivity) cfg.qpos
    have lo (p) (hp : p∈C) : c*u<p.w := by
      obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
      exact (mul_lt_mul_of_pos_left (active q hq) cp).trans_le (kr q p hp).2.1
    have nct := updateCounts epos cp (lag_ok cfg) counts rs kc' lo
    have ntop (p) (hp : p ∈ R∪C) : p.w≤2^d*ep := by
      rcases mem_union.mp hp with hr|hc
      · exact (mem_filter.mp hr).2
      · obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hc
        have hh := (kr q p hp).2.2
        change p.w≤u
        linarith only [hh,(buck q (ys hq)).2]
    have nsep := mergedApart sep rs (ys.trans sp)
      (fun p hp hy => (active p hy).not_ge (mem_filter.mp hp).2)
      (fun p _ q hq => (kr p q hq).1) (fun p _ => ka p)
    obtain ⟨final,menus,fc,mcs,mf,ms,rec⟩ := ih (R∪C) ntop nct nsep
    let allM (j:ℕ) := if j=d then fresh else menus j
    refine ⟨final,allM,fc,?_,mf,?_,?_⟩
    · intro j
      by_cases eq : j=d <;> simp only [allM,eq,ite_true,ite_false]
      · exact fs
      · exact mcs j
    · intro j z hz
      by_cases eq : j=d
      · subst j; exact fm z (by simpa [allM] using hz)
      · exact ms j z (by simpa [allM,eq] using hz)
    · intro p hp a ha
      have oldHit (q) (hq : q∈R∪C) (haq : a∈q.rows) :
          (∃ z ∈ final,Hits T a z) ∨ ∃ j<d+1,∃ z ∈ allM j,Hits T a z := by
        rcases rec q hq a haq with hh|⟨j,hj,z,hz,hit⟩
        · exact .inl hh
        · exact .inr ⟨j,by omega,z,by simpa [allM,ne_of_lt hj] using hz,hit⟩
      have now (z) (hz : z ∈ fresh) (hit : Hits T a z) :
          ∃ j<d+1,∃ z ∈ allM j,Hits T a z := ⟨d,by omega,z,by simpa [allM] using hz,hit⟩
      by_cases high : u<p.w
      · have hp' : p∈activeSet := mem_filter.mpr ⟨hp,high⟩
        by_cases hy : p∈Y
        · rcases kh p a ha with ⟨z,hz,hit⟩|⟨q,hq,haq⟩
          · exact .inr (now z (mem_union_right _ (mem_biUnion.mpr ⟨p,hy,hz⟩)) hit)
          · exact oldHit q (mem_union_right _ (mem_biUnion.mpr ⟨p,hy,hq⟩)) haq
        · obtain ⟨z,hz,hit⟩ := det p hp' hy a ha
          exact .inr (now z (mem_union_left _ hz) hit)
      · exact oldHit p (mem_union_left _ (mem_filter.mpr ⟨hp,le_of_not_gt high⟩)) ha
end Queue

/-- A concrete permissible choice; every parameter depends only on the
Helly number, not on the input size or on the test resolution. -/
def params (n : ℕ) : Params n := by
  let L := (n+1)*n^n+(n+1)
  let D := 3*((n:ℝ)+2*(n:ℝ)^2)+1
  let K := 4*(2*((n:ℝ)+1)*n+16*((n:ℝ)+1))+1
  let A := 5+(K+2)*D
  let Q := 8*((n:ℝ)+1)*D*A^((L^(n+1))^2)+1
  have d : 0<D := by dsimp [D]; positivity
  have k : 0<K := by dsimp [K]; positivity
  have a : 2<A := by dsimp [A]; nlinarith only [mul_pos (by linarith only [k] : 0<K+2) d]
  have q : 0<8*((n:ℝ)+1)*D*A^((L^(n+1))^2) := by
    have ap : 0<A := by linarith
    positivity
  exact ⟨L,D,K,A,Q,le_rfl,d,k.le,a,by dsimp [Q]; linarith,by dsimp [Q]; linarith,
    by dsimp [D]; linarith,by dsimp [A]; linarith,by dsimp [Q]; linarith,
    by dsimp [K]; linarith⟩

/-- From one initially grouped family of actual covers to the complete global
menu. Empty families, equality at the terminal scale, and all final tests are
included. The sole geometric approximation input is uniform on label subsets.
The bound depends on n, cfg and J only. -/
theorem familyTests {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {M n N J : ℕ}
    (E : Set V) (H : Fin M → Fin (n+1) → V → Prop)
    (hd : Module.finrank ℝ V < n+1)
    (aff : ∀ a i, ∃ (g : Module.Dual ℝ V) (u : ℝ), ∀ x ∈ E, H a i x ↔ u < g x)
    (covers : ∀ a, ∀ x ∈ E, ∃ j, H a j x)
    (P : Fin N → V) (pos : ∀ x, P x ∈ E)
    (T : Trace M (n+1) N) (tr : ∀ a i x, x ∈ T a i ↔ H a i (P x))
    (b : Fin (n+1) → ℝ) (total : ∑ i,b i=(N:ℝ)) (bupper : ∀ i,b i≤N)
    (hN : 0<N) (cfg : Params n) (one : 1≤J)
    (approx : ∀ U : Finset (Fin N), U.Nonempty →
      ∃ lib : Finset (Finset (Fin N)), lib.card ≤ J ∧ ∀ a i, ∃ X ∈ lib,
      X ⊆ T a i ∩ U ∧ 2*((n:ℝ)+1)*cfg.Q*(((T a i ∩ U).card:ℝ)-X.card) ≤ U.card)
    (hne : E.Nonempty)
    (helly : IsLeast {k : ℕ | ∀ S : Finset (Set V), (∀ F ∈ S, Convex ℝ F) →
      (¬ ∃ x ∈ E, ∀ F ∈ S, x ∈ F) →
      ∃ T ⊆ S, T.card ≤ k ∧ ¬ ∃ x ∈ E, ∀ F ∈ T, x ∈ F} (n+1))
    (B₀ : Fin (n+1) → Finset (Fin N)) (γ : ℝ) (nonneg : 0 ≤ γ)
    (margin : ∀ j, (2*(n:ℝ)+1)*γ < b j)
    (upper : ∀ a j, ((T a j).card:ℝ) ≤ b j+γ)
    (inner : ∀ a j, B₀ j ⊆ T a j)
    (loss : ∀ a j, ((T a j \ B₀ j).card:ℝ) ≤ γ)
    (ε : ℝ) (e0 : 0<ε) (_e1 : ε<1) :
    ∃ (final : Finset (Test (n+1) N)) (menus : ℕ → Finset (Test (n+1) N)),
      final.card ≤ bound n cfg J ∧ (∀ j,(menus j).card ≤ bound n cfg J) ∧
      (∀ z ∈ final,b z.1-ε*N ≤ (z.2.card:ℝ)) ∧
      (∀ j z,z ∈ menus j → b z.1+(2^j*ε*N)/cfg.Q/2 ≤ (z.2.card:ℝ)) ∧
      ∀ a,(∃ z ∈ final,Hits T a z) ∨ ∃ j:ℕ, 2^j*ε≤1 ∧ ∃ z ∈ menus j,Hits T a z := by
  classical
  by_cases hm : Nonempty (Fin M)
  · let root : Node T b := {
      rows := univ
      nonempty := ⟨hm.some,mem_univ _⟩
      core := fun _ => ∅
      w := N
      positive := Nat.cast_pos.mpr hN
      apart := by simp
      inner := by simp
      low := by intro i; simpa using sub_nonpos.mpr (bupper i) }
    let ep := ε*N
    have ep0 : 0<ep := mul_pos e0 (Nat.cast_pos.mpr hN)
    have existsD : ∃ d:ℕ, 1≤2^d*ε := by
      obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ)<2 by norm_num)
      exact ⟨j,(div_le_iff₀ e0).mp hj.le⟩
    let d := Nat.find existsD
    have cap : (N:ℝ) ≤ 2^d*ep := by
      have bnd : 1≤2^d*ε := Nat.find_spec existsD
      simpa only [ep,← mul_assoc,one_mul] using mul_le_mul_of_nonneg_right bnd (Nat.cast_nonneg N)
    have ext := extractTransversal E hne H P pos T tr B₀ b γ nonneg total margin upper inner loss
      (smallSubcover E H aff helly)
    obtain ⟨final,menus,fc,mc,fm,mm,hit⟩ := finish cfg ep ep0
      (children E H hd aff covers ext P pos T tr b total cfg one approx)
      (prune E H hd aff covers P pos T tr b total cfg approx hne helly B₀ γ nonneg margin upper inner loss)
      d {root} (fun p hp => by simpa only [mem_singleton.mp hp] using cap)
      (fun t => by
        have le := (card_filter_le {root} (fun p:Node T b => p.w≤2^t*ep))
        rw [card_singleton] at le
        exact le.trans (Nat.le_add_right _ _))
      (by simp)
    refine ⟨final,menus,fc,mc,fm,fun j z hz => ?_,fun a => ?_⟩
    · simpa only [ep,← mul_assoc] using mm j z hz
    · rcases hit root (mem_singleton_self _) a (mem_univ _) with hh|⟨j,hj,hh⟩
      · exact .inl hh
      · exact .inr ⟨j,(lt_of_not_ge (Nat.find_min existsD hj)).le,hh⟩
  · exact ⟨∅,fun _ => ∅,by simp,by simp,by simp,by simp,fun a => (hm ⟨a⟩).elim⟩

end
end Vale.WindowForest
