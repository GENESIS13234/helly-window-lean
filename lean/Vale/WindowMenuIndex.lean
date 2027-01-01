import Vale.WindowUpper
import Vale.WindowBlockScale

/-! Flatten all geometric menus into a *single finite family*, preserving
duplicates from distinct scales as separate indices. The distinguished full
set controls the split population even when none of the menus contains it. -/
namespace Vale.WindowMenuIndex
open Finset WindowUpper
open scoped Classical
noncomputable section

structure Book (n : ℕ) where
  idx : Type
  [fintype : Fintype idx]
  full : idx
  T : idx → Finset (Fin n)
  k : idx → ℕ

attribute [instance] Book.fintype

abbrev Tag {n : ℕ} (J : ℕ) (F : Finset (Test n)) (S : ℕ → Finset (Test n)) :=
  Option (Sum (↥F) (Σ j : Fin J, ↥(S j)))

def item {n J : ℕ} {F : Finset (Test n)} {S : ℕ → Finset (Test n)} :
    Tag J F S → Test n
  | none => (0,univ)
  | some (.inl u) => u.val
  | some (.inr ⟨_,u⟩) => u.val

def book {n : ℕ} (J : ℕ) (F : Finset (Test n)) (S : ℕ → Finset (Test n)) : Book n :=
  ⟨Tag J F S,none,fun i => (item i).2,fun i => (item i).1⟩

theorem book_full {n : ℕ} (J : ℕ) (F : Finset (Test n)) (S : ℕ → Finset (Test n)) :
    (book J F S).T (book J F S).full=univ := rfl

theorem cost_identity {n : ℕ} (J : ℕ) (F : Finset (Test n)) (S : ℕ → Finset (Test n))
    (cost : Test n → ℝ) :
    ∑ i : Tag J F S,cost (item i) =
      cost (0,univ) + (∑ z ∈ F,cost z) + ∑ j ∈ range J, ∑ z ∈ S j,cost z := by
  classical
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [item,Fintype.sum_sigma,Finset.sum_coe_sort]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ z ∈ S j,cost z) J]
  ring

theorem book_card {n J C : ℕ} (F : Finset (Test n)) (S : ℕ → Finset (Test n))
    (fc : F.card ≤ C) (sc : ∀ j<J,(S j).card ≤ C) :
    Fintype.card (book J F S).idx ≤ 1+C*(J+1) := by
  classical
  let Z := Option (Sum (↥F) (Σ j : Fin J, ↥(S j)))
  have compare : Fintype.card (book J F S).idx = @Fintype.card Z inferInstance :=
    Fintype.card_congr (Equiv.refl _)
  rw [compare]
  dsimp only [Z]
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe]
  have sum := sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin J))) =>
    show Fintype.card ↥(S j) ≤ C by simpa only [Fintype.card_coe] using sc j j.isLt)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  simp only [Fintype.card_coe,Nat.cast_id] at sum
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm C J]
  omega

theorem book_safe {n r J : ℕ} (F : Finset (Test n)) (S : ℕ → Finset (Test n))
    (bad : Finset (Fin n → Fin r))
    (cov : ∀ w ∈ bad, w ∈ menuBad r F ∨ ∃ j<J,w∈menuBad r (S j))
    (w : Fin n → Fin r)
    (sat : ∀ i : (book J F S).idx, ∀ a, (book J F S).k i <
      (((book J F S).T i).filter (fun x => w x=a)).card) : w∉bad := by
  classical
  intro hw
  have miss (L : Finset (Test n)) (tag : ↥L → Tag J F S) (atTag : ∀ z,item (tag z)=z.val) :
      w ∉ menuBad r L := by
    intro hbad
    obtain ⟨z,hz,hwz⟩ := mem_biUnion.mp hbad
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hwz
    have bs := (mem_filter.mp ha).2
    let u : ↥L := ⟨z,hz⟩
    have ok := sat (tag u) a
    change (item (tag u)).1 < hits (item (tag u)).2 a w at ok
    rw [atTag] at ok
    exact ok.not_ge bs
  rcases cov w hw with h|⟨j,hj,h⟩
  · exact miss F (fun z => some (.inl z)) (fun _ => rfl) h
  · exact miss (S j) (fun z => some (.inr ⟨⟨j,hj⟩,z⟩)) (fun _ => rfl) h

/-- Coarse polynomial test-count control, sufficient for block selection.
It holds also when J=0. -/
theorem count_at_mean {n J C : ℕ} (F : Finset (Test n)) (S : ℕ → Finset (Test n))
    (m : ℝ) (hm : 1 ≤ m) (hmJ : (2:ℝ)^(J-1) ≤ m) (fc : F.card ≤ C)
    (sc : ∀ j<J,(S j).card ≤ C) : (Fintype.card (book J F S).idx:ℝ) ≤ ((C:ℝ)+1)*(2+m) := by
  have Jlt : ((J-1:ℕ):ℝ) < 2^(J-1) := by exact_mod_cast (show J-1 < 2^(J-1) from Nat.lt_two_pow_self)
  have JJ : J ≤ (J-1)+1 := by omega
  have jr : (J:ℝ) ≤ ((J-1:ℕ):ℝ)+1 := by exact_mod_cast JJ
  have wr : (Fintype.card (book J F S).idx:ℝ) ≤ 1+(C:ℝ)*((J:ℝ)+1) := by
    exact_mod_cast book_card F S fc sc
  nlinarith only [wr,mul_le_mul_of_nonneg_left (show (J:ℝ)≤m+1 by linarith only [jr,Jlt,hmJ])
    (Nat.cast_nonneg (α:=ℝ) C),hm]


/-- Geometry supplies one finite, fixed, all-colour family for the recursive
probability argument. All bounds precede sampling and the distinguished
full test has budget zero. -/
theorem packMenus {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Set V}
    {n h t r C : ℕ} {c : ℝ} (P : Fin n → ↥E) (hh : 0<h) (hc : 0<c)
    (hm : 1≤(n:ℝ)/r) (menus : HasWindowMenus h t r C c P) :
    let m := (n:ℝ)/r
    ∃ B : Book n,B.T B.full=univ ∧
      (Fintype.card B.idx:ℝ) ≤ ((C:ℝ)+1)*(2+m) ∧
      (∑ i : B.idx,(m+1)^(B.k i)*Real.exp (2-((B.T i).card:ℝ)/r))
        ≤ WindowBlockScale.costK t C c * WindowBlockScale.unitRate h t m ∧
      ∀ w : Fin n → Fin r,(∀ i : B.idx, ∀ a,
        B.k i < ((B.T i).filter (fun x => w x=a)).card) → ¬WindowFail E t P w := by
  classical
  let m := (n:ℝ)/r
  obtain ⟨J,F,S,hmJ,fc,sc,fmean,smean,cover⟩ := menus
  let B := book J F S
  have mp : 0<m := zero_lt_one.trans_le hm
  have expand (k : ℕ) : m*bias m h t k = m/h + ((k:ℝ)-(t:ℝ)/h)*Real.log m := by
    unfold bias; field_simp [mp.ne']
  let μ (z : Test n) := (z.2.card:ℝ)/r
  have hcost := WindowBlockScale.terminal_cost_sum h t C J hh m c hm hc Prod.fst μ F S fc sc
    (fun z hz => ⟨(fmean z hz).1,by rw [←expand];exact (fmean z hz).2⟩)
    (fun j hj z hz => ⟨(smean j hj z hz).1,by rw [←expand];exact (smean j hj z hz).2⟩)
  refine ⟨B,rfl,count_at_mean F S m hm hmJ fc sc,?_,?_⟩
  · let cost (z : Test n) := (m+1)^z.1*Real.exp (2-μ z)
    change (∑ i : Tag J F S,cost (item i)) ≤ _
    rw [cost_identity]
    have full : cost (0,univ)=Real.exp (2-m) := by simp [cost,μ,m]
    rw [full]; exact hcost
  · intro w ok bad
    exact book_safe F S _ cover w ok ((windowBad_spec E r t n P w).mpr bad)

end
end Vale.WindowMenuIndex
