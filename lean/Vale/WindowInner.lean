import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Order-prefix lifting for one-sided approximation by comparison traces.
A library of reliable comparisons yields genuine inner approximations, not a
symmetric-difference cover. The construction uses a fixed grid of rank tests.
-/

namespace Vale.WindowInner

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The positive pair trace of a total order given by a rank permutation. -/
def orderPairs (ρ : α ≃ Fin n) : Finset (α × α) :=
  univ.filter (fun p => ρ p.1 < ρ p.2)

/-- The prefix of a total order with at most `r` positions. -/
def rankPrefix (ρ : α ≃ Fin n) (r : ℕ) : Finset α :=
  univ.filter (fun a => (ρ a).val < r)

/-- The row of asserted successors of a label. -/
def succs (R : Finset (α × α)) (a : α) : Finset α :=
  univ.filter (fun x => (a,x) ∈ R)

/-- Labels certified to have one-based rank at most `s`, using only R. -/
def rankTest (R : Finset (α × α)) (n s : ℕ) : Finset α :=
  univ.filter (fun a => n - (succs R a).card ≤ s)

private theorem order_row (ρ : α ≃ Fin n) (a : α) :
    (succs (orderPairs ρ) a).card = n - 1 - (ρ a).val := by
  rw [← Fin.card_Ioi (ρ a)]
  apply card_bijective ρ ρ.bijective
  intro b
  simp [succs, orderPairs]

private theorem rowTotal (S : Finset (α × α)) :
    ∑ a : α, (succs S a).card = S.card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := S) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  apply card_bij (fun b _ => (a,b))
  · intro b hb
    simpa [succs] using hb
  · intro b _ c _ h
    exact congrArg Prod.snd h
  · rintro ⟨c,b⟩ hb
    simp only [mem_filter] at hb
    obtain ⟨hm,rfl⟩ := hb
    exact ⟨b, by simpa [succs] using hm, rfl⟩

private theorem trueRank_add_missing (ρ : α ≃ Fin n) (R : Finset (α × α))
    (hR : R ⊆ orderPairs ρ) (a : α) :
    (ρ a).val + 1 + (succs (orderPairs ρ \ R) a).card = n - (succs R a).card := by
  classical
  have hsub : succs R a ⊆ succs (orderPairs ρ) a := by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,hR (mem_filter.mp hb).2⟩
  have split : succs (orderPairs ρ \ R) a = succs (orderPairs ρ) a \ succs R a := by
    ext b
    simp [succs]
  rw [split, card_sdiff_of_subset hsub, order_row ρ a]
  have hh := card_le_card hsub
  rw [order_row] at hh
  have hh' := (ρ a).isLt
  omega

/-- Quantitative, dimension-free lift: the chosen grid test is an actual
subset of the prefix, and at most `2*(w-1) + missing/w` labels are lost. -/
theorem rankTest_error (ρ : α ≃ Fin n) (R : Finset (α × α)) (hR : R ⊆ orderPairs ρ)
    (r w : ℕ) (hw : 0 < w) :
    rankTest R n (r / w * w) ⊆ rankPrefix ρ r ∧
    ((rankPrefix ρ r) \ rankTest R n (r / w * w)).card ≤
      2 * (w - 1) + (orderPairs ρ \ R).card / w := by
  classical
  let M := orderPairs ρ \ R
  let j := r / w * w
  have hj : j ≤ r := Nat.div_mul_le_self _ _
  have hj' : r < j + w := by
    have hh := Nat.mod_add_div r w
    have hh' := Nat.mod_lt r hw
    dsimp [j]
    rw [Nat.mul_comm w (r/w)] at hh
    omega
  constructor
  · intro a ha
    have ha' := (mem_filter.mp ha).2
    have eqn := trueRank_add_missing ρ R hR a
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  let B := univ.filter (fun a => w ≤ (succs M a).card)
  let D := univ.filter (fun a => r - 2*(w-1) ≤ (ρ a).val ∧ (ρ a).val < r)
  have dnum : D.card ≤ 2*(w-1) := by
    have h := card_le_card_of_injOn (s := D) (t := Ico (r-2*(w-1)) r)
      (fun a => (ρ a).val) (fun a ha => mem_Ico.mpr (mem_filter.mp ha).2)
      (fun a _ b _ eqn => ρ.injective (Fin.ext eqn))
    rw [Nat.card_Ico] at h
    omega
  have bnum : B.card ≤ M.card / w := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    calc
      B.card * w = ∑ _a ∈ B, w := by simp
      _ ≤ ∑ a ∈ B, (succs M a).card :=
        sum_le_sum (fun _ ha => (mem_filter.mp ha).2)
      _ ≤ ∑ a : α, (succs M a).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = M.card := rowTotal M
  have covers : rankPrefix ρ r \ rankTest R n j ⊆ D ∪ B := by
    intro a ha
    obtain ⟨hp,ht⟩ := mem_sdiff.mp ha
    have hr := (mem_filter.mp hp).2
    by_cases hb : a ∈ B
    · exact mem_union_right _ hb
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,hr⟩
    have hsmall : (succs M a).card < w := Nat.lt_of_not_ge (fun h =>
      hb (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hbig : j < n - (succs R a).card := Nat.lt_of_not_ge (fun h =>
      ht (mem_filter.mpr ⟨mem_univ _,h⟩))
    have he : (ρ a).val + 1 + (succs M a).card = n - (succs R a).card :=
      trueRank_add_missing ρ R hR a
    omega
  exact (card_le_card covers).trans ((card_union_le _ _).trans (Nat.add_le_add dnum bnum))

/-- `X` is a genuine inner approximant to `A` at reciprocal accuracy `k`
on a universe of size `N`. -/
def Approximates {β : Type*} [DecidableEq β] (lib : Finset (Finset β)) (A : Finset β)
    (k N : ℕ) : Prop := ∃ X ∈ lib, X ⊆ A ∧ k * (A \ X).card ≤ N

/-- A single fixed library for *all* prefixes of *all* the orders, built
without access to the ranks when forming the actual tests. -/
theorem prefixLibrary {Θ : Type*} (k : ℕ) (hk : 0 < k)
    (ρ : Θ → α ≃ Fin n) (lib : Finset (Finset (α × α)))
    (good : ∀ t, Approximates lib (orderPairs (ρ t)) ((3*k)^2) (n*n)) :
    ∃ L : Finset (Finset α), L.card ≤ lib.card * (3*k+1) ∧
      ∀ t r, r ≤ n → Approximates L (rankPrefix (ρ t) r) k n := by
  classical
  let K := 3*k
  have hK : 0 < K := by dsimp [K]; omega
  let w := n / K + 1
  have hw : 0 < w := Nat.succ_pos _
  have hsmall : K * (w - 1) ≤ n := by simp [w, Nat.mul_div_le]
  have hlarge : n < K*w := by
    have hn := Nat.mod_add_div n K
    have hm := Nat.mod_lt n hK
    dsimp [w]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let L := (lib ×ˢ range (K+1)).image (fun p => rankTest p.1 n (p.2*w))
  refine ⟨L, card_image_le.trans (by simp [K]),?_⟩
  intro t r hr
  obtain ⟨R, hR, hs, he⟩ := good t
  let M := (orderPairs (ρ t) \ R).card
  have hM : K^2 * M ≤ n*n := he
  let b := M/w
  have hb : K*b ≤ n := by
    by_contra! hh
    have h' : n*n < (K*w)*(K*b) := calc
      n*n < (n+1)*(n+1) := by nlinarith
      _ ≤ (K*w)*(K*b) := Nat.mul_le_mul hlarge hh
    have h'' : (K*w)*(K*b) ≤ n*n := calc
      (K*w)*(K*b) = K^2 * (b*w) := by simp [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ K^2 * M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := hM
    omega
  have hgrid : r/w < K+1 := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    simpa [Nat.add_mul] using (show r < K*w+w by omega)
  obtain ⟨hsub,hloss⟩ := rankTest_error (ρ t) R hs r w hw
  refine ⟨_, mem_image.mpr ⟨(R,r/w), mem_product.mpr ⟨hR,mem_range.mpr hgrid⟩,rfl⟩,hsub,?_⟩
  change (rankPrefix (ρ t) r \ _).card ≤ 2 * (w-1) + b at hloss
  calc
    k * _ ≤ k * (2*(w-1)+b) := Nat.mul_le_mul_left _ hloss
    _ ≤ n := by
      dsimp [K] at hb hsmall
      nlinarith only [hsmall,hb]

private noncomputable def sortedRank {β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : α ≃ Fin (Fintype.card α) := by
  letI := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv

private theorem sortedRank_lt {β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) (a b : α) :
    sortedRank f hf a < sortedRank f hf b ↔ f a < f b := by
  letI := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt

/-- A downward-closed subset of a finite order is the prefix of its own size. -/
theorem lower_is_prefix (ρ : α ≃ Fin n) (S : Finset α)
    (lower : ∀ a b, ρ a < ρ b → b ∈ S → a ∈ S) :
    S = rankPrefix ρ S.card := by
  classical
  have hc := card_image_of_injective S ρ.injective
  ext x
  simp only [rankPrefix,mem_filter,mem_univ,true_and]
  constructor
  · intro hx
    have hsub : Iic (ρ x) ⊆ S.image ρ := by
      intro j hj
      have hj' := mem_Iic.mp hj
      refine mem_image.mpr ⟨ρ.symm j,?_,ρ.apply_symm_apply j⟩
      rcases hj'.lt_or_eq with hl | he
      · exact lower _ _ (by simpa using hl) hx
      · simpa [he] using hx
    have h := card_le_card hsub
    rw [Fin.card_Iic, hc] at h
    omega
  · intro hx
    by_contra hn
    have hsub : S.image ρ ⊆ Iio (ρ x) := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      apply mem_Iio.mpr
      by_contra! h
      rcases h.lt_or_eq with hl | he
      · exact hn (lower _ _ hl ha)
      · exact hn (ρ.injective he ▸ ha)
    have h := card_le_card hsub
    rw [Fin.card_Iio,hc] at h
    omega
/-- Fixed library for unions of a bounded number of traces. -/
theorem unionsOfLibraries {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (T : Θ → ι → Finset α) (ℒ : ι → Finset (Finset α)) (k N C : ℕ)
    (size : ∀ i, (ℒ i).card ≤ C)
    (approx : ∀ t i, Approximates (ℒ i) (T t i) (k * Fintype.card ι) N) :
    ∃ L : Finset (Finset α), L.card ≤ C ^ Fintype.card ι ∧
      ∀ t, Approximates L (univ.biUnion (T t)) k N := by
  classical
  let L := (univ : Finset (∀ i, ↥(ℒ i))).image
    (fun f => univ.biUnion (fun i => (f i).val))
  refine ⟨L,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
    simpa using (Finset.prod_le_prod' (s := (univ : Finset ι)) (g := fun _ => C)
      (fun i _ => size i))
  intro t
  choose X hm hs he using approx t
  let f (i) : ℒ i := ⟨X i,hm i⟩
  refine ⟨_,mem_image.mpr ⟨f,mem_univ _,rfl⟩,?_,?_⟩
  · intro a ha
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hi,hs i hx⟩
  have sub : univ.biUnion (T t) \ univ.biUnion X ⊆ univ.biUnion (fun i => T t i \ X i) := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hi',fun hx => hn (mem_biUnion.mpr ⟨i,hi,hx⟩)⟩⟩
  let m := Fintype.card ι
  change k * (univ.biUnion (T t) \ univ.biUnion X).card ≤ N
  apply Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := ι))
  calc
    m * (k * _) ≤ (k*m) * ∑ i, (T t i \ X i).card := by
      rw [← Nat.mul_assoc, Nat.mul_comm m k]
      exact Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i, (k*m)*(T t i \ X i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : ι, N := sum_le_sum (fun i _ => he i)
    _ = m*N := by simp [m]

private theorem maskApprox (L : Finset (Finset α)) (A B : Finset α) (k N : ℕ)
    (h : Approximates L A k N) :
    Approximates (L.image (fun X => X ∩ B)) (A ∩ B) k N := by
  classical
  obtain ⟨X,hx,hs,he⟩ := h
  refine ⟨_,mem_image_of_mem _ hx,inter_subset_inter_right hs,?_⟩
  apply le_trans _ he
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨ha,hb⟩ := mem_inter.mp hz
  exact mem_sdiff.mpr ⟨ha,fun hm => hn (mem_inter.mpr ⟨hm,hb⟩)⟩

/-- Coefficient presentation of an affine functional in parameter space. -/
structure Form (d : ℕ) where
  c : ℝ
  v : Fin d → ℝ

def Form.atPoint {d : ℕ} (f : Form d) (y : Fin d → ℝ) : ℝ :=
  f.c + ∑ j, f.v j * y j

def Form.minus {d : ℕ} (f g : Form d) : Form d :=
  ⟨f.c - g.c, fun j => f.v j - g.v j⟩

private theorem at_minus {d : ℕ} (f g : Form d) (y : Fin d → ℝ) :
    (f.minus g).atPoint y = f.atPoint y - g.atPoint y := by
  simp only [Form.atPoint,Form.minus,sub_mul,sum_sub_distrib]
  ring

def Form.scale {d : ℕ} (s : ℝ) (f : Form d) : Form d :=
  ⟨s*f.c,fun j => s*f.v j⟩

private theorem at_scale {d : ℕ} (s : ℝ) (f : Form d) (y : Fin d → ℝ) :
    (f.scale s).atPoint y = s*f.atPoint y := by
  simp [Form.atPoint,Form.scale,mul_add,Finset.mul_sum,mul_assoc]

/-- Each label may choose a weak or a strict inequality. This is required
for a canonical tie-break in the comparison family. -/
def positive (weak : Bool) (x : ℝ) : Prop := if weak then 0 ≤ x else 0 < x

noncomputable def trace {d : ℕ} (F : α → Form d) (weak : α → Bool) (y : Fin d → ℝ) :
    Finset α := by classical exact univ.filter (fun a => positive (weak a) ((F a).atPoint y))

noncomputable def cut {d : ℕ} (F : α → Form d) (b : Bool) (s : ℝ) (y : Fin d → ℝ) :
    Finset α := by classical exact univ.filter (fun a => positive b (s - (F a).atPoint y))

def HasLib {Θ : Type*} (F : Θ → Finset α) (k C : ℕ) : Prop :=
  ∃ L : Finset (Finset α), L.card ≤ C ∧ ∀ t, Approximates L (F t) k (Fintype.card α)

private theorem cutLibrary {d k C : ℕ} (hk : 0 < k) (F : α → Form d)
    (comp : ∀ (G : α × α → Form d) (w : α × α → Bool),
      HasLib (trace G w) ((3*k)^2) C) :
    ∃ L : Finset (Finset α), L.card ≤ C*(3*k+1) ∧
      ∀ y s b, Approximates L (cut F b s y) k (Fintype.card α) := by
  classical
  let idn := Fintype.equivFin α
  let key (y : Fin d → ℝ) (a : α) := toLex ((F a).atPoint y,idn a)
  have inj (y) : Function.Injective (key y) := by
    intro a b h
    exact idn.injective (congrArg (fun z => (ofLex z).2) h)
  let ρ y := sortedRank (key y) (inj y)
  let G (p : α × α) := (F p.2).minus (F p.1)
  let w (p : α × α) := decide (idn p.1 < idn p.2)
  have eqn (y) : trace G w y = orderPairs (ρ y) := by
    ext ⟨a,b⟩
    simp only [trace,orderPairs,mem_filter,mem_univ,true_and,ρ,sortedRank_lt,key,
      Prod.Lex.toLex_lt_toLex,G,w,at_minus,positive]
    by_cases h : idn a < idn b <;> simp [h] <;> grind
  obtain ⟨D,hD,ha⟩ := comp G w
  have good (y) : Approximates D (orderPairs (ρ y)) ((3*k)^2)
      (Fintype.card α * Fintype.card α) := by
    rw [← eqn]
    simpa [Fintype.card_prod] using ha y
  obtain ⟨L,hL,hl⟩ := prefixLibrary k hk ρ D good
  refine ⟨L,hL.trans (Nat.mul_le_mul_right _ hD),?_⟩
  intro y s b
  let S := cut F b s y
  have low (a c : α) (hlt : ρ y a < ρ y c) (hc : c ∈ S) : a ∈ S := by
    have hh := (sortedRank_lt (key y) (inj y) a c).mp hlt
    have hval := Prod.Lex.toLex_lt_toLex.mp hh
    have hle : (F a).atPoint y ≤ (F c).atPoint y := hval.elim le_of_lt (fun z => z.1.le)
    simp only [S,cut,mem_filter,mem_univ,true_and,positive] at hc ⊢
    cases b <;> simp_all <;> linarith
  have e := lower_is_prefix (ρ y) S low
  change Approximates L S k _
  rw [e]
  exact hl y S.card S.card_le_univ

def Form.tail {d : ℕ} (f : Form (d+1)) : Form d :=
  ⟨f.c,fun j => f.v j.succ⟩

noncomputable def Form.threshold {d : ℕ} (f : Form (d+1)) : Form d :=
  f.tail.scale (- (|f.v 0|)⁻¹)

private theorem eval_split {d : ℕ} (f : Form (d+1)) (y : Fin (d+1) → ℝ) :
    f.atPoint y = f.v 0 * y 0 + f.tail.atPoint (fun j => y j.succ) := by
  unfold Form.atPoint
  rw [Fin.sum_univ_succ]
  simp [Form.tail]
  ring

private theorem pos_mult (b : Bool) (a x : ℝ) (ha : 0 < a) :
    positive b (a*x) ↔ positive b x := by
  cases b <;> simp [positive,ha]

private theorem hit_threshold {d : ℕ} (f : Form (d+1)) (y : Fin (d+1) → ℝ)
    (b sign : Bool) (hn : if sign then 0 < f.v 0 else f.v 0 < 0) :
    positive b (f.atPoint y) ↔ positive b
      ((if sign then y 0 else -(y 0)) - f.threshold.atPoint (fun j => y j.succ)) := by
  rw [eval_split,Form.threshold,at_scale]
  cases sign
  · simp only [Bool.false_eq_true,if_false] at hn ⊢
    conv_rhs => rw [← pos_mult b (-(f.v 0)) _ (neg_pos.mpr hn)]
    congr 1
    rw [abs_of_neg hn]
    field_simp [hn.ne]
    ring
  · simp only [if_true] at hn ⊢
    conv_rhs => rw [← pos_mult b (f.v 0) _ hn]
    congr 1
    rw [abs_of_pos hn]
    field_simp [hn.ne']
    ring

private abbrev Groups := Option (Bool × Bool)

private noncomputable def groupMask {d : ℕ} (F : α → Form (d+1))
    (weak : α → Bool) (i : Groups) : Finset α := by
  classical
  exact univ.filter (fun a => match i with
    | none => (F a).v 0 = 0
    | some (s,b) => (if s then 0 < (F a).v 0 else (F a).v 0 < 0) ∧ weak a = b)

private noncomputable def groupTrace {d : ℕ} (F : α → Form (d+1))
    (weak : α → Bool) (y : Fin (d+1) → ℝ) (i : Groups) : Finset α :=
  (match i with
  | none => trace (fun a => (F a).tail) weak (fun j => y j.succ)
  | some (s,b) => cut (fun a => (F a).threshold) b (if s then y 0 else -(y 0))
      (fun j => y j.succ)) ∩ groupMask F weak i

private theorem group_union {d : ℕ} (F : α → Form (d+1)) (weak : α → Bool)
    (y : Fin (d+1) → ℝ) :
    univ.biUnion (groupTrace F weak y) = trace F weak y := by
  classical
  ext a
  simp only [mem_biUnion,mem_univ,true_and,trace,mem_filter]
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | none =>
      obtain ⟨hp,hz⟩ := mem_inter.mp hi
      have hz' : (F a).v 0 = 0 := (mem_filter.mp hz).2
      simpa [eval_split (F a) y,hz'] using (mem_filter.mp hp).2
    | some p =>
      obtain ⟨s,b⟩ := p
      obtain ⟨hp,hg⟩ := mem_inter.mp hi
      simp only [groupMask,mem_filter,mem_univ,true_and] at hg
      obtain ⟨hs,hw⟩ := hg
      rw [hw]
      exact (hit_threshold (F a) y b s hs).mpr (mem_filter.mp hp).2
  · intro h
    by_cases hz : (F a).v 0 = 0
    · refine ⟨none,mem_inter.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa [eval_split (F a) y,hz] using h⟩
    let s : Bool := decide (0 < (F a).v 0)
    have hs : if s then 0 < (F a).v 0 else (F a).v 0 < 0 := by
      by_cases hp : 0 < (F a).v 0
      · simpa [s,hp] using hp
      · simpa [s,hp] using (lt_of_le_of_ne (le_of_not_gt hp) hz)
    refine ⟨some (s,weak a),mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      by simpa [groupMask] using (And.intro hs (rfl : weak a = weak a))⟩⟩
    exact (hit_threshold (F a) y (weak a) s hs).mp h

universe u

/-- Uniform one-sided bracketing for *all* affine-sign families of bounded
parameter dimension, on arbitrary finite label types, including mixed weak
and strict signs. The constant precedes the label type and its size. -/
theorem uniform_affine (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {β : Type u} [Fintype β] [DecidableEq β]
      (F : β → Form d) (w : β → Bool), HasLib (trace F w) k C := by
  induction d generalizing k with
  | zero =>
    refine ⟨1,?_⟩
    intro β _ _ F w
    let y₀ : Fin 0 → ℝ := Fin.elim0
    refine ⟨{trace F w y₀},by simp,?_⟩
    intro y
    have hh : y = y₀ := Subsingleton.elim _ _
    subst y
    exact ⟨_,mem_singleton_self _,Subset.rfl,by simp⟩
  | succ d ih =>
    let J := k*5
    have hJ : 0 < J := by dsimp [J]; omega
    obtain ⟨D,hD⟩ := ih J hJ
    obtain ⟨C,hC⟩ := ih ((3*J)^2) (by positivity)
    let B := max D (C*(3*J+1))
    refine ⟨B^5,?_⟩
    intro β _ _ F w
    classical
    obtain ⟨L₀,s₀,a₀⟩ := hD (fun a => (F a).tail) w
    obtain ⟨L₁,s₁,a₁⟩ := cutLibrary hJ (fun a => (F a).threshold) hC
    let source (i : Groups) := match i with
      | none => L₀
      | some _ => L₁
    let ℒ (i : Groups) := (source i).image (fun X => X ∩ groupMask F w i)
    have hcard : Fintype.card Groups = 5 := by decide
    have size (i) : (ℒ i).card ≤ B := by
      apply card_image_le.trans
      cases i with
      | none => exact s₀.trans (Nat.le_max_left ..)
      | some _ => exact s₁.trans (Nat.le_max_right ..)
    have good (y) (i) : Approximates (ℒ i) (groupTrace F w y i)
        (k * Fintype.card Groups) (Fintype.card β) := by
      rw [hcard]
      cases i with
      | none => exact maskApprox _ _ _ _ _ (a₀ (fun j => y j.succ))
      | some p =>
        obtain ⟨s,b⟩ := p
        exact maskApprox _ _ _ _ _ (a₁ (fun j => y j.succ) (if s then y 0 else -y 0) b)
    obtain ⟨L,sz,all⟩ := unionsOfLibraries (groupTrace F w) ℒ k (Fintype.card β) B size good
    refine ⟨L,by simpa only [hcard] using sz,?_⟩
    intro y
    rw [← group_union F w y]
    exact all y

/-- Manuscript's labelled halfspace inner library at reciprocal integer
accuracy. The uniform constant precedes the ambient space, label count,
configuration, and restricted label set. -/
theorem halfspaceInnerLibrary (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (hd : Module.finrank ℝ V ≤ d) {N : ℕ} (P : Fin N → V) (U : Finset (Fin N)),
      ∃ L : Finset (Finset (Fin N)), L.card ≤ C ∧
        ∀ (g : Module.Dual ℝ V) (b : ℝ),
          Approximates L (U.filter (fun a => b < g (P a))) k U.card := by
  classical
  choose c hc using fun m : ℕ => uniform_affine.{0} (m+1) k hk
  refine ⟨(range (d+1)).sup c,?_⟩
  intro V _ _ _ hd N P U
  let m := Module.finrank ℝ V
  let B := Module.finBasis ℝ V
  let F (a : U) : Form (m+1) := ⟨0,Fin.cons (1 : ℝ) (fun i => B.repr (P a.val) i)⟩
  obtain ⟨D,hD,good⟩ := @hc m (↥U) _ _ F (fun _ => false)
  let emb : (↥U) ↪ Fin N := Function.Embedding.subtype _
  let L := D.image (fun A => A.map emb)
  have hm : m ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le hd)
  refine ⟨L, card_image_le.trans (hD.trans (Finset.le_sup hm)),?_⟩
  intro g b
  let y : Fin (m+1) → ℝ := Fin.cons (-b) (fun i => g (B i))
  let T := trace F (fun _ => false) y
  have eqval (a : U) : (F a).atPoint y = -b + g (P a.val) := by
    have eqn := congrArg (fun x => g x) (B.sum_repr (P a.val))
    simp only [map_sum, map_smul, smul_eq_mul] at eqn
    simp [F,y,Form.atPoint,Fin.sum_univ_succ]
    exact eqn
  have memT (a : U) : a ∈ T ↔ b < g (P a.val) := by
    simp only [T,trace,mem_filter,mem_univ,true_and,positive,Bool.false_eq_true,ite_false,eqval]
    constructor <;> intro h <;> linarith
  have eqn : T.map emb = U.filter (fun a => b < g (P a)) := by
    ext a
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨j.property,(memT j).mp hj⟩
    · intro h
      obtain ⟨ha,hg⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨a,ha⟩,(memT _).mpr hg,rfl⟩
  obtain ⟨X,hX,hsub,herr⟩ := good y
  rw [← eqn]
  refine ⟨X.map emb,mem_image_of_mem _ hX,map_subset_map.mpr hsub,?_⟩
  rw [← map_sdiff,card_map]
  simpa only [Fintype.card_coe] using herr


/-- The same one-sided approximation for every union of at most `h` caps:
the input is a finite family with the actual upper-bound cardinality
premise. An empty family and an empty restricted label set are included. -/
theorem halfspaceUnionInnerLibrary (d h k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (hd : Module.finrank ℝ V ≤ d) {N : ℕ} (P : Fin N → V) (U : Finset (Fin N)),
      ∃ L : Finset (Finset (Fin N)), L.card ≤ C ∧
        ∀ A : Finset (Module.Dual ℝ V × ℝ), A.card ≤ h →
          Approximates L (A.biUnion (fun p => U.filter (fun a => p.2 < p.1 (P a))))
            k U.card := by
  classical
  obtain ⟨C, hh⟩ := halfspaceInnerLibrary.{u} d (k*(h+1)) (Nat.mul_pos hk (Nat.succ_pos _))
  refine ⟨2^C,?_⟩
  intro V _ _ _ hd N P U
  obtain ⟨D,hD,good⟩ := hh hd P U
  let L := D.powerset.image (fun S => S.biUnion id)
  refine ⟨L,card_image_le.trans ?_,?_⟩
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hD
  intro A hA
  let T (p : Module.Dual ℝ V × ℝ) := U.filter (fun a => p.2 < p.1 (P a))
  choose X hX hs he using (fun p : Module.Dual ℝ V × ℝ => good p.1 p.2)
  have inc : A.image X ⊆ D := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact hX p
  let S := (A.image X).biUnion id
  refine ⟨S,mem_image.mpr ⟨A.image X,mem_powerset.mpr inc,rfl⟩,?_,?_⟩
  · intro z hz
    obtain ⟨Z,hZ,hz⟩ := mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hZ
    exact mem_biUnion.mpr ⟨p,hp,hs p hz⟩
  have sub : A.biUnion T \ S ⊆ A.biUnion (fun p => T p \ X p) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hz,fun hm =>
      hn (mem_biUnion.mpr ⟨X p,mem_image_of_mem X hp,hm⟩)⟩⟩
  change k * (A.biUnion T \ S).card ≤ U.card
  apply Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos h)
  calc
    (h+1)*(k * _) ≤ (k*(h+1)) * ∑ p ∈ A, (T p \ X p).card := by
      rw [← Nat.mul_assoc,Nat.mul_comm (h+1) k]
      exact Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p ∈ A, (k*(h+1))*(T p \ X p).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ A, U.card := sum_le_sum (fun p _ => he p)
    _ ≤ (h+1)*U.card := by
      simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (hA.trans (Nat.le_succ _))

/-- Lemma 4 verbatim in real-error form, for unions of up to h affine
halfspaces, including the single-cap case h=1. -/
theorem halfspaceUnionInnerReal (d h : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (hd : Module.finrank ℝ V ≤ d) {N : ℕ} (P : Fin N → V) (U : Finset (Fin N)),
      ∃ L : Finset (Finset (Fin N)), L.card ≤ C ∧ ∀ A : Finset (Module.Dual ℝ V × ℝ),
        A.card ≤ h →
        let T := A.biUnion (fun p => U.filter (fun a => p.2 < p.1 (P a)))
        ∃ X ∈ L, X ⊆ T ∧ ((T \ X).card : ℝ) ≤ η * U.card := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / η)
  have hkp : 0 < k := by exact_mod_cast ((one_div_pos.mpr hη).trans hk)
  have href : 1 ≤ (k : ℝ)*η := ((div_lt_iff₀ hη).mp hk).le
  obtain ⟨C,hh⟩ := halfspaceUnionInnerLibrary.{u} d h k hkp
  refine ⟨C,?_⟩
  intro V _ _ _ hd N P U
  obtain ⟨L,sz,all⟩ := hh hd P U
  refine ⟨L,sz,?_⟩
  intro A hA
  let T := A.biUnion (fun p => U.filter (fun a => p.2 < p.1 (P a)))
  obtain ⟨X,hm,hs,he⟩ := all A hA
  refine ⟨X,hm,hs,?_⟩
  have he' : (k : ℝ)*(T \ X).card ≤ U.card := by exact_mod_cast he
  calc
    ((T \ X).card : ℝ) ≤ ((k : ℝ)*η)*(T \ X).card := by
      simpa using mul_le_mul_of_nonneg_right href (Nat.cast_nonneg (T \ X).card)
    _ = η*((k : ℝ)*(T \ X).card) := by ring
    _ ≤ η*U.card := mul_le_mul_of_nonneg_left he' hη.le

end Vale.WindowInner
