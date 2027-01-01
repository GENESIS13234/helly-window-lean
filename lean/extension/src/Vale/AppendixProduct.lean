import Vale.FiniteRamsey
import Vale.NonShatter
import Vale.Extraction
import Vale.WindowAffine
import Mathlib.Data.Finset.Sort

/-! Appendix A: an independent choice at every coordinate.
We color a set of times by the complete truth table on comparison profiles
of the cover assignments onto that set. This is equivalent to the ordered
surjection coloring in the manuscript, and avoids arbitrary choices of order.
-/
namespace Vale
open Finset
noncomputable section

/-- A simultaneous finite Ramsey bound for all set sizes up to k. -/
private theorem simultaneousRamsey (k m c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ col : Finset ℕ → Fin c, ∃ T ⊆ S, m ≤ T.card ∧
      ∀ U W, U ⊆ T → W ⊆ T → U.card = W.card →
        U.card ≤ k → col U = col W := by
  induction k with
  | zero =>
    refine ⟨m, fun S hs col => ⟨S, Finset.Subset.rfl, hs, ?_⟩⟩
    intro U W _ _ he hk
    have hu : U = ∅ := card_eq_zero.mp (by omega)
    have hw : W = ∅ := card_eq_zero.mp (by omega)
    rw [hu, hw]
  | succ k ih =>
    obtain ⟨A, ha⟩ := ih
    obtain ⟨N, hn⟩ := finiteHypergraphRamsey (k+1) A c hc
    refine ⟨N, ?_⟩
    intro S hs col
    obtain ⟨T, hTS, hTA, z, hz⟩ := hn S hs col
    obtain ⟨W, hWT, hWm, hW⟩ := ha T hTA col
    refine ⟨W, hWT.trans hTS, hWm, ?_⟩
    intro U X hU hX he hk
    by_cases h : U.card ≤ k
    · exact hW U X hU hX he h
    · have hh : U.card = k+1 := by omega
      exact (hz U (hU.trans hWT) hh).trans
        (hz X (hX.trans hWT) (by omega)).symm

private def times {h : ℕ} (f : Fin h → ℕ) : Finset ℕ := univ.image f
private def profile {h : ℕ} (f : Fin h → ℕ) : Fin h → Fin h → Bool :=
  fun i j => decide (f i < f j)

private theorem mem_times {h : ℕ} (f : Fin h → ℕ) (i : Fin h) :
    f i ∈ times f := mem_image_of_mem f (mem_univ _)

private theorem eq_of_times_profile {h : ℕ} {f g : Fin h → ℕ}
    (ht : times f = times g) (hp : profile f = profile g) : f = g := by
  have cmp (i j : Fin h) : f i < f j ↔ g i < g j := by
    have e := congrFun (congrFun hp i) j
    simpa only [profile, decide_eq_decide] using e
  have eq : ∀ n : ℕ, ∀ i, g i = n → f i = g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      rcases lt_trichotomy (f i) (g i) with hl | he | hg
      · have mem : f i ∈ times g := ht ▸ mem_times f i
        obtain ⟨j, _, hj⟩ := mem_image.mp mem
        have lj : g j < n := by omega
        have ee := ih (g j) lj j rfl
        have lt : f j < f i := (cmp j i).mpr (by omega)
        omega
      · exact he
      · have mem : g i ∈ times f := ht.symm ▸ mem_times g i
        obtain ⟨j, _, hj⟩ := mem_image.mp mem
        have lj : g j < n := by have := (cmp j i).mp (by omega); omega
        have ee := ih (g j) lj j rfl
        omega
  funext i
  exact eq (g i) i rfl

/-- Strict refinement of the partition into equal-time blocks increases the
number of distinct tags. -/
private theorem times_lt_of_refinement {h : ℕ} {f g : Fin h → ℕ}
    (refinement : ∀ i j, g i = g j → f i = f j)
    (i j : Fin h) (fij : f i = f j) (gij : g i ≠ g j) :
    (times f).card < (times g).card := by
  classical
  let pick (b : ↥(times g)) : Fin h := (mem_image.mp b.property).choose
  have pick_spec (b : ↥(times g)) : g (pick b) = b.val :=
    (mem_image.mp b.property).choose_spec.2
  let p (b : ↥(times g)) : ↥(times f) := ⟨f (pick b), mem_times f _⟩
  have eq (k : Fin h) : (p ⟨g k, mem_times g k⟩).val = f k := by
    exact refinement _ _ (pick_spec ⟨g k, mem_times g k⟩)
  have onto : Function.Surjective p := by
    intro a
    obtain ⟨k, _, hk⟩ := mem_image.mp a.property
    exact ⟨⟨g k, mem_times g k⟩, Subtype.ext ((eq k).trans hk)⟩
  have noinj : ¬ Function.Injective p := by
    intro inj
    have eq' : p ⟨g i, mem_times g i⟩ = p ⟨g j, mem_times g j⟩ :=
      Subtype.ext ((eq i).trans (fij.trans (eq j).symm))
    exact gij (congrArg Subtype.val (inj eq'))
  have le := Fintype.card_le_of_surjective p onto
  have lt : Fintype.card ↥(times f) < Fintype.card ↥(times g) := by
    by_contra! h
    exact noinj ((Fintype.bijective_iff_surjective_and_card p).mpr
      ⟨onto, le_antisymm h le⟩).1
  simpa only [Fintype.card_coe] using lt


/-- We use the range cardinal rather than introducing an ordering convention
into the statement. -/
private theorem times_card_le {h : ℕ} (f : Fin h → ℕ) : (times f).card ≤ h := by
  simpa only [times,card_univ,Fintype.card_fin] using
    (card_image_le (s := (univ : Finset (Fin h))) (f := f))

private theorem times_card_le_of_kernel {h : ℕ} {f g : Fin h → ℕ}
    (hyp : ∀ i j, g i = g j → f i = f j) :
    (times f).card ≤ (times g).card := by
  classical
  let pick (a : ↥(times f)) : Fin h := (mem_image.mp a.property).choose
  let P (a : ↥(times f)) : ↥(times g) := ⟨g (pick a),mem_times g _⟩
  have spec (a : ↥(times f)) : f (pick a)=a.val := (mem_image.mp a.property).choose_spec.2
  have inj : Function.Injective P := by
    intro a b e
    apply Subtype.ext
    rw [←spec a,←spec b]
    exact hyp _ _ (congrArg Subtype.val e)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective P inj

private theorem times_card_of_kernel {h : ℕ} {f g : Fin h → ℕ}
    (kernel : ∀ i j, g i = g j ↔ f i = f j) :
    (times f).card = (times g).card :=
  le_antisymm (times_card_le_of_kernel (fun i j => (kernel i j).mp))
    (times_card_le_of_kernel (fun i j => (kernel i j).mpr))

/-- h+1 disjoint, ordered reserved times for each block of a partition.
The slots of two coordinates in the same block are identical. -/
private structure Reservoir {h : ℕ} (f : Fin h → ℕ) (T : Finset ℕ) where
  slot : Fin h → Fin (h+1) → ℕ
  mem : ∀ i k,slot i k ∈ T
  before : ∀ i j k l, f i < f j → slot i k < slot j l
  same : ∀ i j k, f i = f j → slot i k = slot j k
  inject : ∀ i,Function.Injective (slot i)

private theorem reservoir_block {h : ℕ} {f : Fin h → ℕ} {T : Finset ℕ}
    (R : Reservoir f T) (i j : Fin h) (k l : Fin (h+1))
    (e : R.slot i k = R.slot j l) : f i = f j := by
  rcases lt_trichotomy (f i) (f j) with ht|ht|ht
  · exact False.elim (ne_of_lt (R.before i j k l ht) e)
  · exact ht
  · exact False.elim (ne_of_gt (R.before j i l k ht) e)

/-- Construct the slots by ordering the finite range of f, then spacing
its distinct values into consecutive blocks in the homogeneous family. -/
private theorem reservoir_exists {h : ℕ} (f : Fin h → ℕ) (T : Finset ℕ)
    (hM : h*(h+1) ≤ T.card) : Nonempty (Reservoir f T) := by
  classical
  let M := h*(h+1)
  let order := Fintype.orderIsoFinOfCardEq ↥T (Fintype.card_coe T)
  let e (z : Fin M) : ℕ := (order (Fin.castLE hM z)).val
  have emem (z : Fin M) : e z ∈ T := (order (Fin.castLE hM z)).property
  have elt (a b : Fin M) : e a < e b ↔ a < b := by
    change order (Fin.castLE hM a) < order (Fin.castLE hM b) ↔ a < b
    rw [order.lt_iff_lt]
    rfl
  have einj : Function.Injective e := by
    intro a b he
    rcases lt_trichotomy a b with ht | ht | ht
    · exact False.elim (ne_of_lt ((elt a b).mpr ht) he)
    · exact ht
    · exact False.elim (ne_of_gt ((elt b a).mpr ht) he)
  let q := (times f).card
  have qle : q ≤ h := times_card_le f
  let rankOrder := Fintype.orderIsoFinOfCardEq ↥(times f) (Fintype.card_coe (times f))
  let r (i : Fin h) : Fin q := rankOrder.symm ⟨f i,mem_times f i⟩
  have rlt (i j : Fin h) : r i < r j ↔ f i < f j := rankOrder.symm.lt_iff_lt
  have req (i j : Fin h) (eq : f i = f j) : r i = r j :=
    congrArg rankOrder.symm (Subtype.ext eq)
  have rpos (i : Fin h) (k : Fin (h+1)) :
      (r i).val * (h+1) + k.val < M := by
    have hk : k.val < h+1 := k.isLt
    have hr : (r i).val < h := (r i).isLt.trans_le qle
    dsimp [M]
    calc
      _ < (r i).val * (h+1) + (h+1) := Nat.add_lt_add_left hk _
      _ = ((r i).val+1)*(h+1) := by rw [Nat.add_mul,one_mul]
      _ ≤ h*(h+1) := Nat.mul_le_mul_right _ (by omega)
  let slot (i : Fin h) (k : Fin (h+1)) :=
    e ⟨(r i).val*(h+1)+k.val,rpos i k⟩
  refine ⟨⟨slot,fun i k => emem _,?_,?_,?_⟩⟩
  · intro i j k l hr
    apply (elt _ _).mpr
    change (r i).val*(h+1)+k.val < (r j).val*(h+1)+l.val
    have hr' : (r i).val + 1 ≤ (r j).val := (rlt i j).mpr hr
    calc
      _ < ((r i).val+1)*(h+1) := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left k.isLt _
      _ ≤ (r j).val*(h+1)+l.val :=
        (Nat.mul_le_mul_right _ hr').trans (Nat.le_add_right _ _)
  · intro i j k he
    apply congrArg e
    apply Fin.ext
    exact congrArg (fun p : Fin q => p.val*(h+1)+k.val) (req i j he)
  · intro i k l he
    apply Fin.ext
    have he' := congrArg Fin.val (einj he)
    change (r i).val*(h+1)+k.val = (r i).val*(h+1)+l.val at he'
    omega

private def Cover {V : Type*} {h : ℕ} (E : Set V) (H : ℕ → Fin h → V → Prop)
    (f : Fin h → ℕ) := ∀ x ∈ E, ∃ i,H (f i) i x

private def Transport {V : Type*} {h : ℕ} (E : Set V) (H : ℕ → Fin h → V → Prop)
    (T : Finset ℕ) : Prop :=
  ∀ f g : Fin h → ℕ, times f ⊆ T → times g ⊆ T →
    (times f).card = (times g).card → profile f = profile g → Cover E H f → Cover E H g

/-- Equal-time blocks are remapped as indivisible units. -/
private theorem reservoir_remap {V : Type*} {h : ℕ} (E : Set V) (H : ℕ → Fin h → V → Prop)
    {T : Finset ℕ} {f : Fin h → ℕ} (R : Reservoir f T)
    (transport : Transport E H T) (hf : times f ⊆ T) (cov : Cover E H f)
    (t : Fin h → Fin (h+1)) (same : ∀ i j, f i = f j → t i = t j) :
    Cover E H (fun i => R.slot i (t i)) := by
  let g : Fin h → ℕ := fun i => R.slot i (t i)
  have hg : times g ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact R.mem i _
  have kernel (i j : Fin h) : g i = g j ↔ f i = f j := by
    constructor
    · exact reservoir_block R i j _ _
    · intro eq
      change R.slot i (t i) = R.slot j (t j)
      rw [same i j eq]
      exact R.same i j _ eq
  have he : profile f = profile g := by
    funext i j
    apply decide_eq_decide.mpr
    constructor
    · exact R.before i j _ _
    · intro e
      rcases lt_trichotomy (f i) (f j) with ht|ht|ht
      · exact ht
      · exact False.elim ((ne_of_lt e) ((kernel i j).mpr ht))
      · exact False.elim ((not_lt_of_ge (R.before j i _ _ ht).le) e)
  exact transport f g hf hg (times_card_of_kernel kernel) he cov

/-- The dimension obstruction splits a nonsingleton block. -/
private theorem reservoir_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {h L : ℕ} (E : Set V) (H : ℕ → Fin h → V → Prop)
    (hd : Module.finrank ℝ V < h)
    (affine : ∀ a < L, ∀ i, IsWindowCap E (H a i))
    (extract : ∀ K : ℕ → Fin h → Prop,
        (∀ x ∈ E, ∃ a < L, ∃ i, K a i ∧ H a i x) →
        ∃ f : Fin h → ℕ, (∀ i, f i < L ∧ K (f i) i) ∧ Cover E H f)
    {T : Finset ℕ} {f : Fin h → ℕ} (R : Reservoir f T)
    (tbound : ∀ a ∈ T,a < L)
    (remap : ∀ t : Fin h → Fin (h+1),
      (∀ i j, f i = f j → t i = t j) → Cover E H (fun i => R.slot i (t i)))
    (i j : Fin h) (fij : f i = f j) (hij : i ≠ j) :
    ∃ g : Fin h → ℕ, times g ⊆ T ∧ (times f).card < (times g).card ∧ Cover E H g := by
  classical
  let cast (k : Fin h) : Fin (h+1) := Fin.castLE (by omega) k
  let time (k : Fin h) := R.slot i (cast k)
  let base (u : Fin h) := R.slot u 0
  let gk (k : Fin h) (u : Fin h) :=
    R.slot u (if f u = f i then cast k else 0)
  have gcov (k : Fin h) : Cover E H (gk k) :=
    remap _ (fun u v e => by rw [e])
  have aff (k : Fin h) : IsWindowCap E (H (time k) i) :=
    affine _ (tbound _ (R.mem _ _)) _
  let normal (k : Fin h) := (aff k).choose
  let threshold (k : Fin h) := (aff k).choose_spec.choose
  have rep (k : Fin h) (x : V) (hx : x ∈ E) :
      H (time k) i x ↔ threshold k < normal k x :=
    (aff k).choose_spec.choose_spec x hx
  obtain ⟨p, missing⟩ := noShatter hd normal threshold
  let K (a : ℕ) (u : Fin h) : Prop :=
    if f u = f i then ∃ k : Fin h, a = time k ∧ (u ≠ i ∨ ¬ p k) ∧ (u ≠ j ∨ p k)
    else a = base u
  have Kcover : ∀ x ∈ E, ∃ a < L, ∃ u, K a u ∧ H a u x := by
    intro x hx
    by_contra miss
    apply missing x
    intro k
    rw [← rep k x hx]
    constructor
    · intro hi
      by_contra hp
      apply miss
      refine ⟨time k,tbound _ (R.mem _ _),i,?_,hi⟩
      simp only [K,if_pos rfl]
      exact ⟨k,rfl,Or.inr hp,Or.inl hij⟩
    · intro hp
      obtain ⟨u,hu⟩ := gcov k x hx
      by_cases hui : u=i
      · subst u
        simpa [gk,time] using hu
      · exfalso
        apply miss
        by_cases hr : f u = f i
        · refine ⟨time k,tbound _ (R.mem _ _),u,?_,?_⟩
          · simp only [K,if_pos hr]
            exact ⟨k,rfl,Or.inl hui,Or.inr hp⟩
          · change H (gk k u) u x at hu
            simpa [gk,time,hr,R.same u i (cast k) hr] using hu
        · refine ⟨base u,tbound _ (R.mem _ _),u,?_,?_⟩
          · simp [K,hr,base]
          · change H (gk k u) u x at hu
            simpa [gk,hr,base] using hu
  obtain ⟨g,hg,cg⟩ := extract K Kcover
  have gtime (u : Fin h) : ∃ k : Fin (h+1), g u = R.slot u k := by
    have hkeep := (hg u).2
    by_cases hr : f u = f i
    · simp only [K,if_pos hr] at hkeep
      obtain ⟨k,hk,_,_⟩ := hkeep
      exact ⟨cast k,hk.trans (R.same u i _ hr).symm⟩
    · simp only [K,if_neg hr,base] at hkeep
      exact ⟨0,hkeep⟩
  have gsubset : times g ⊆ T := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk⟩ := gtime u
    rw [hk]
    exact R.mem u k
  have refine' (u v : Fin h) (e : g u = g v) : f u = f v := by
    obtain ⟨k,hk⟩ := gtime u
    obtain ⟨l,hl⟩ := gtime v
    exact reservoir_block R u v k l (hk.symm.trans (e.trans hl))
  have gij : g i ≠ g j := by
    intro e
    have hi := (hg i).2
    have hj := (hg j).2
    simp only [K,if_pos rfl] at hi
    simp only [K,if_pos fij.symm] at hj
    obtain ⟨k,hk,hp,_⟩ := hi
    obtain ⟨l,hl,_,hp'⟩ := hj
    have kt : k=l := by
      apply Fin.ext
      exact congrArg (fun z : Fin (h+1) => z.val) (R.inject i (hk.symm.trans (e.trans hl)))
    subst l
    exact (hp.resolve_left (fun h => h rfl)) (hp'.resolve_left (fun h => h rfl))
  exact ⟨g,gsubset,times_lt_of_refinement refine' i j fij gij,cg⟩

/-- A homogeneous family of h(h+1) rows, together with the geometric
hypotheses, has the complete box. -/
private theorem product_of_homogeneous {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {h L : ℕ} (hh : 0 < h) (E : Set V)
    (H : ℕ → Fin h → V → Prop) (hd : Module.finrank ℝ V < h)
    (affine : ∀ a < L, ∀ i, IsWindowCap E (H a i))
    (rows : ∀ a < L, ∀ x ∈ E, ∃ i,H a i x)
    (extract : ∀ K : ℕ → Fin h → Prop,
        (∀ x ∈ E, ∃ a < L, ∃ i, K a i ∧ H a i x) →
        ∃ f : Fin h → ℕ, (∀ i, f i < L ∧ K (f i) i) ∧ Cover E H f)
    (T : Finset ℕ) (hM : h*(h+1) ≤ T.card) (tbound : ∀ a ∈ T,a < L)
    (transport : Transport E H T) :
    ∃ box : Fin h → Bool → ℕ,
        (∀ i t, box i t < L) ∧
        Function.Injective (fun p : Fin h × Bool => box p.1 p.2) ∧
        ∀ c : Fin h → Bool, Cover E H (fun i => box i (c i)) := by
  classical
  let ok (q : ℕ) := ∃ f : Fin h → ℕ, times f ⊆ T ∧ (times f).card = q ∧ Cover E H f
  have has : ok 1 := by
    have ne : T.Nonempty := card_pos.mp ((Nat.mul_pos hh (by omega)).trans_le hM)
    obtain ⟨a,ha⟩ := ne
    let f : Fin h → ℕ := fun _ => a
    have ht : times f = {a} := by
      ext z
      simp only [times,mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨i,rfl⟩; rfl
      · intro hz; exact ⟨⟨0,hh⟩,hz.symm⟩
    exact ⟨f, by rw [ht]; exact singleton_subset_iff.mpr ha,
      by rw [ht,card_singleton], rows _ (tbound _ ha)⟩
  let q := Nat.findGreatest ok h
  obtain ⟨f, hf, hfq, covf⟩ := Nat.findGreatest_spec (show 1 ≤ h by omega) has
  obtain ⟨R⟩ := reservoir_exists f T hM
  have remap := reservoir_remap E H R transport hf covf
  have finj : Function.Injective f := by
    by_contra hn
    obtain ⟨i,j,fij,hij⟩ := Function.not_injective_iff.mp hn
    obtain ⟨g,hg,hgt,cg⟩ := reservoir_split E H hd affine extract R tbound remap i j fij hij
    have qge : (times g).card ≤ q := Nat.le_findGreatest (times_card_le g)
      (show ok (times g).card from ⟨g,hg,rfl,cg⟩)
    omega
  let b (v : Bool) : Fin (h+1) := ⟨if v then 1 else 0,by cases v <;> simp <;> omega⟩
  have binj : Function.Injective b := by
    intro a d e
    cases a <;> cases d <;> simp_all [b]
  let box (i : Fin h) (v : Bool) := R.slot i (b v)
  refine ⟨box,fun i v => tbound _ (R.mem _ _),?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,d⟩ e
    have ri : f i = f j := reservoir_block R i j _ _ e
    have eq := finj ri
    subst j
    have vv : a = d := binj (R.inject i e)
    subst d
    rfl
  · intro c
    exact remap (fun i => b (c i)) (fun i j eq => by rw [finj eq])

/-- The abstract selection lemma has the same geometric assumptions as
Appendix A: genuine affine caps, a dimension below h and the extraction
property of a single initial family. The row tags are distinct. -/
theorem appendixProductAbstract (h : ℕ) (hh : 0 < h) :
    ∃ L : ℕ, 2 ≤ L ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    ∀ (E : Set V) (H : ℕ → Fin h → V → Prop),
      Module.finrank ℝ V < h →
      (∀ a < L, ∀ i, IsWindowCap E (H a i)) →
      (∀ a < L, ∀ x ∈ E, ∃ i, H a i x) →
      (∀ K : ℕ → Fin h → Prop,
        (∀ x ∈ E, ∃ a < L, ∃ i, K a i ∧ H a i x) →
        ∃ f : Fin h → ℕ, (∀ i, f i < L ∧ K (f i) i) ∧
          ∀ x ∈ E, ∃ i, H (f i) i x) →
      ∃ box : Fin h → Bool → ℕ,
        (∀ i t, box i t < L) ∧
        Function.Injective (fun p : Fin h × Bool => box p.1 p.2) ∧
        ∀ c : Fin h → Bool, ∀ x ∈ E, ∃ i, H (box i (c i)) i x := by
  classical
  let M := h * (h+1)
  let C := (Fin h → Fin h → Bool) → Bool
  let c := Fintype.card C
  have hc : 0 < c := Fintype.card_pos
  obtain ⟨N, hn⟩ := simultaneousRamsey h M c hc
  let L := max N 2
  refine ⟨L, le_max_right _ _, ?_⟩
  intro V _ _ _ E H hd affine rows extract
  let cover := Cover E H
  let tab (U : Finset ℕ) : C := fun p =>
    decide (∃ f : Fin h → ℕ, times f = U ∧ profile f = p ∧ cover f)
  let ec := Fintype.equivFin C
  let col (U : Finset ℕ) : Fin c := ec (tab U)
  obtain ⟨T, hT, hM, hom⟩ := hn (range L) (by simpa [L] using (le_max_left N 2)) col
  have tbound (a : ℕ) (ha : a ∈ T) : a < L := mem_range.mp (hT ha)
  -- Any two assignments with the same time profile on equal-sized supports
  -- in the homogeneous family have the same cover status.
  have transport : Transport E H T := by
    intro f g hf hg he hp hcov
    have le : (times f).card ≤ h := by
      simpa only [times, card_univ, Fintype.card_fin] using
        (card_image_le (s := (univ : Finset (Fin h))) (f := f))
    have ce := hom (times f) (times g) hf hg he le
    have te : tab (times f) = tab (times g) := ec.injective ce
    have ht : tab (times f) (profile g) = true := by
      simp only [tab, decide_eq_true_eq]
      exact ⟨f, rfl, hp, hcov⟩
    rw [te] at ht
    obtain ⟨f', hft, hfp, hf'⟩ := (decide_eq_true_eq.mp ht)
    exact (eq_of_times_profile hft hfp) ▸ hf'
  exact product_of_homogeneous hh E H hd affine rows extract T hM tbound transport

/-- Appendix A in the actual initial families of manuscript Section 2.
All weights and errors here are multiplied by the positive label count N.
The mass lower bound for each individual cap is a derived property of
the jointly covering rows and the upper bounds, so it is not assumed.
The conclusion allows all independent choices, not just two whole rows.
-/
def AppendixAProductTarget : Prop :=
  ∀ n : ℕ, ∃ L : ℕ, 2 ≤ L ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    ∀ (E : Set V), E.Nonempty → RestrictedHelly E (n+1) →
    ∀ (N : ℕ), 0 < N →
    ∀ (P : Fin N → ↥E) (H : Fin L → Fin (n+1) → V → Prop)
      (T : Fin L → Fin (n+1) → Finset (Fin N))
      (B : Fin (n+1) → Finset (Fin N)) (b : Fin (n+1) → ℝ) (γ : ℝ),
      0 < γ →
      (∑ j,b j=(N:ℝ)) →
      (∀ j,(N:ℝ)/(2*((n:ℝ)+1)) ≤ b j) →
      (((n:ℝ)+1+2)^2*γ < (N:ℝ)/(4*((n:ℝ)+1))) →
      (∀ a i, IsWindowCap E (H a i)) →
      (∀ a x, x ∈ E → ∃ i,H a i x) →
      (∀ a i j, j ∈ T a i ↔ H a i (P j).val) →
      (∀ a i, B i ⊆ T a i) →
      (∀ a i, ((T a i).card:ℝ) ≤ b i+γ) →
      (∀ a i, ((T a i \ B i).card:ℝ) ≤ γ) →
      ∃ box : Fin (n+1) → Bool → Fin L,
        Function.Injective (fun p : Fin (n+1) × Bool => box p.1 p.2) ∧
        ∀ c : Fin (n+1) → Bool, ∀ x ∈ E, ∃ i,H (box i (c i)) i x

theorem appendixAProduct : AppendixAProductTarget := by
  classical
  intro n
  obtain ⟨L,hL,absProof⟩ := appendixProductAbstract (n+1) (by omega)
  refine ⟨L,hL,?_⟩
  intro V _ _ _ E ne helly N hN P H T B b γ hg total low tiny aff covers trace inner upper loss
  have margin := extractionMargin b γ hg.le low tiny
  have ext := extractTransversal E ne H (fun j => (P j).val)
    (fun j => (P j).property) T trace B b γ hg.le total margin upper inner loss
    (smallSubcover E H aff helly)
  obtain ⟨f,G,inj,img,neG,hG,dim⟩ := WindowAffine.intrinsicModel E ne helly
  have inE (x) (hx : x ∈ G) : f x ∈ E := (Set.ext_iff.mp img _).mp (Set.mem_image_of_mem f hx)
  let NatH (a : ℕ) (i : Fin (n+1)) (x) : Prop :=
    if ha : a < L then H ⟨a,ha⟩ i (f x) else False
  have eval (a : Fin L) (i : Fin (n+1)) (x) :
      NatH a.val i x ↔ H a i (f x) := by simp [NatH,a.isLt]
  have cap (a : ℕ) (ha : a < L) (i : Fin (n+1)) :
      IsWindowCap G (NatH a i) := by
    obtain ⟨g,u,w⟩ := WindowAffine.cap_preimage f E G inE
      (H ⟨a,ha⟩ i) (aff ⟨a,ha⟩ i)
    exact ⟨g,u,fun x hx => (eval ⟨a,ha⟩ i x).trans (w x hx)⟩
  have rows (a : ℕ) (ha : a < L) (x) (hx : x ∈ G) : ∃ i,NatH a i x := by
    obtain ⟨i,hi⟩ := covers ⟨a,ha⟩ (f x) (inE x hx)
    exact ⟨i,(eval ⟨a,ha⟩ i x).mpr hi⟩
  have eNat (K : ℕ → Fin (n+1) → Prop)
      (cv : ∀ x ∈ G, ∃ a < L, ∃ i,K a i ∧ NatH a i x) :
      ∃ u : Fin (n+1) → ℕ, (∀ i,u i < L ∧ K (u i) i) ∧
        ∀ x ∈ G, ∃ i,NatH (u i) i x := by
    have oldCover : ∀ x ∈ E, ∃ a i,K a.val i ∧ H a i x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := img.symm ▸ hx
      obtain ⟨a,ha,i,hK,hH⟩ := cv y hy
      exact ⟨⟨a,ha⟩,i,hK,(eval ⟨a,ha⟩ i y).mp hH⟩
    obtain ⟨u,hU,hc⟩ := ext (fun a i => K a.val i) oldCover
    refine ⟨fun i => (u i).val,fun i => ⟨(u i).isLt,hU i⟩,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := hc (f x) (inE x hx)
    exact ⟨i,(eval (u i) i x).mpr hi⟩
  obtain ⟨box,hbox,bij,all⟩ := absProof _ G NatH dim cap rows eNat
  refine ⟨fun i c => ⟨box i c,hbox i c⟩,?_ ,?_⟩
  · intro a z he
    apply bij
    exact congrArg Fin.val he
  · intro c x hx
    obtain ⟨y,hy,rfl⟩ := img.symm ▸ hx
    obtain ⟨i,hi⟩ := all c y hy
    exact ⟨i,(eval ⟨box i (c i),hbox i (c i)⟩ i y).mp hi⟩

/-- Unscaled statement: masses are literally uniform label counts divided
by N, matching the paper's Section 2 notation. -/
def AppendixAProductExactTarget : Prop :=
  ∀ h : ℕ, 0 < h → ∃ L : ℕ, 2 ≤ L ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    ∀ (E : Set V), E.Nonempty → RestrictedHelly E h →
    ∀ (N : ℕ), 0 < N →
    ∀ (P : Fin N → ↥E) (H : Fin L → Fin h → V → Prop)
      (T : Fin L → Fin h → Finset (Fin N))
      (B : Fin h → Finset (Fin N)) (b : Fin h → ℝ) (γ : ℝ),
      0 < γ → (∑ j,b j=1) → (∀ j,1/(2*(h:ℝ)) ≤ b j) →
      (((h:ℝ)+2)^2*γ < 1/(4*(h:ℝ))) →
      (∀ a i, IsWindowCap E (H a i)) →
      (∀ a x, x ∈ E → ∃ i,H a i x) →
      (∀ a i j, j ∈ T a i ↔ H a i (P j).val) →
      (∀ a i, B i ⊆ T a i) →
      (∀ a i, ((T a i).card:ℝ)/(N:ℝ) ≤ b i+γ) →
      (∀ a i, ((T a i \ B i).card:ℝ)/(N:ℝ) ≤ γ) →
      ∃ box : Fin h → Bool → Fin L,
        Function.Injective (fun p : Fin h × Bool => box p.1 p.2) ∧
        ∀ c : Fin h → Bool, ∀ x ∈ E, ∃ i,H (box i (c i)) i x

theorem appendixAProductExact : AppendixAProductExactTarget := by
  intro h hh
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  obtain ⟨L,hL,pr⟩ := appendixAProduct n
  refine ⟨L,hL,?_⟩
  intro V _ _ _ E hne he N hN P H T B b γ hg mass low tiny aff cover tr inn upper loss
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let b' (j : Fin (n+1)) := b j*(N:ℝ)
  let γ' := γ*(N:ℝ)
  have hg' : 0 < γ' := mul_pos hg np
  have mass' : ∑ j,b' j=(N:ℝ) := by
    simp only [b',←sum_mul,mass,one_mul]
  have low' (j : Fin (n+1)) : (N:ℝ)/(2*((n:ℝ)+1)) ≤ b' j := by
    calc
      _ = (1/(2*((n:ℝ)+1)))*(N:ℝ) := by ring
      _ ≤ b' j := mul_le_mul_of_nonneg_right
        (by simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using low j) np.le
  have tiny' : ((n:ℝ)+1+2)^2*γ' < (N:ℝ)/(4*((n:ℝ)+1)) := by
    calc
      _ = (((n:ℝ)+1+2)^2*γ)*(N:ℝ) := by dsimp [γ']; ring
      _ < (1/(4*((n:ℝ)+1)))*(N:ℝ) := mul_lt_mul_of_pos_right
        (by simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using tiny) np
      _ = _ := by ring
  have upper' (a : Fin L) (i : Fin (n+1)) : ((T a i).card:ℝ) ≤ b' i+γ' := by
    simpa only [b',γ',add_mul] using (div_le_iff₀ np).mp (upper a i)
  have loss' (a : Fin L) (i : Fin (n+1)) : ((T a i \ B i).card:ℝ) ≤ γ' :=
    (div_le_iff₀ np).mp (loss a i)
  exact pr V E hne he N hN P H T B b' γ' hg' mass' low' tiny' aff cover tr inn upper' loss'

end
end Vale
