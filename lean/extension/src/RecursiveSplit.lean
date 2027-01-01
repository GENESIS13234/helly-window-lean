import BalancedSplit
import ExistenceUpperBridge

namespace Vale.CompanionSmall
open Finset
open scoped Classical
noncomputable section

/-- Lift a split on a canonical Fin index set to any selected labels. -/
theorem split_within {d n k : ℕ} {K:ℝ} (hd : 2≤d) (hK:0≤K)
    (oracle : FullColorOracle d K)
    (P : Fin n → ↥(Set.univ : Set (Vale.Companion.Point d)))
    (S : Finset (Fin n)) (pos : 0<S.card) (hk:k≤S.card) :
    ∃ B⊆S, B.card=k ∧ ∀ g c,
      |((B∩Trace P g c).card:ℝ)-((k:ℝ)/S.card)*((S∩Trace P g c).card:ℝ)|
        ≤ 2*(K+1)*Real.rpow (S.card:ℝ) (Vale.Companion.alpha d) := by
  classical
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin S.card ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let P' (j:Fin S.card) := P (f j)
  obtain ⟨A,hA,adis⟩ := balanced_split hd hK oracle pos hk P'
  let B := A.map f
  have sub : B⊆S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact (e i).property
  refine ⟨B,sub,by simpa [B] using hA,?_⟩
  intro g c
  let T := Trace P g c
  let U := Trace P' g c
  have eq (X:Finset (Fin S.card)) : (X∩U).map f=X.map f∩T := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      refine mem_inter.mpr ⟨mem_map.mpr ⟨i,(mem_inter.mp hi).1,rfl⟩,?_⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_inter.mp hj).1
      exact mem_map.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hj).2).2⟩⟩,rfl⟩
  have full : (univ : Finset (Fin S.card)).map f=S := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact (e i).property
    · intro hj
      exact mem_map.mpr ⟨e.symm ⟨j,hj⟩,mem_univ _,by simp [f]⟩
  have cardB : (B∩T).card = (A∩U).card := by
    rw [←eq A,card_map]
  have cardS : (S∩T).card = U.card := by
    calc
      _ = ((univ : Finset (Fin S.card)).map f∩T).card :=
        congrArg (fun X : Finset (Fin n)=>(X∩T).card) full.symm
      _ = _ := by rw [←eq univ,card_map,univ_inter]
  change |((B∩T).card:ℝ)-((k:ℝ)/S.card)*((S∩T).card:ℝ)|≤_
  rw [cardB,cardS]
  exact adis g c

theorem complementary_counts {ι:Type*} [DecidableEq ι]
    (A S T : Finset ι) (h:A⊆S) :
    ((A∩T).card:ℝ)+(((S\A)∩T).card:ℝ)=((S∩T).card:ℝ) := by
  have union : (A∩T)∪((S\A)∩T)=S∩T := by
    ext j
    by_cases w:j∈A
    · have hj:=h w
      simp [w,hj]
    · simp [w]
  have dis : Disjoint (A∩T) ((S\A)∩T) := by
    rw [disjoint_left]
    intro j ha hb
    exact (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_inter.mp ha).1
  have e := card_union_of_disjoint dis
  rw [union] at e
  exact_mod_cast e.symm

/-- The two balanced child colour counts lie between r/3 and 2r/3. -/
theorem balanced_halves (r:ℕ) (hr:2≤r) :
    let q:=r/2
    let p:=r-q
    (0<q ∧ q<r ∧ 0<p ∧ p<r) ∧
      3*q≥r ∧ 3*q≤2*r ∧ 3*p≥r ∧ 3*p≤2*r := by
  dsimp
  omega

/-- Geometric error reserve: splitting in exact proportions costs only a
summable amount at a terminal colour. The simple 1−1/√r reserve works
uniformly because α≤1/2. -/
def ColorReserve (r:ℕ) : ℝ := 1-1/Real.sqrt (r:ℝ)

theorem reserve_bound {d r q m : ℕ} {K:ℝ} (hd : 2≤d) (hK:0≤K)
    (hr : 0<r) (hq:0<q) (lower:r≤3*q) (upper:3*q≤2*r) :
    (30*(K+1))*Real.rpow (m:ℝ) (Vale.Companion.alpha d)*ColorReserve q +
        2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) (Vale.Companion.alpha d)/(q:ℝ)
      ≤ (30*(K+1))*Real.rpow (m:ℝ) (Vale.Companion.alpha d)*ColorReserve r := by
  let a := Vale.Companion.alpha d
  let R := (r:ℝ)
  let Q := (q:ℝ)
  let E := (K+1)*Real.rpow (m:ℝ) a
  have rp : 0<R := by dsimp [R]; exact_mod_cast hr
  have qp : 0<Q := by dsimp [Q]; exact_mod_cast hq
  have r1 : 1≤R := by dsimp [R]; exact_mod_cast (show 1≤r by omega)
  have rl : R≤3*Q := by dsimp [R,Q]; exact_mod_cast lower
  have ru : 3*Q≤2*R := by dsimp [R,Q]; exact_mod_cast upper
  have ep : 0≤E := by dsimp [E]; positivity
  have sr : 0<Real.sqrt R := Real.sqrt_pos.2 rp
  have sq : 0<Real.sqrt Q := Real.sqrt_pos.2 qp
  have powR : Real.rpow R a≤Real.sqrt R := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le r1 (alpha_half d hd)
  have total : 2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) a≤2*E*Real.sqrt R := by
    push_cast
    change 2*(K+1)*(R*(m:ℝ))^a ≤ _
    rw [Real.mul_rpow rp.le (Nat.cast_nonneg m)]
    have h := mul_le_mul_of_nonneg_left powR (show 0≤2*E by positivity)
    dsimp [E] at h
    convert h using 1 <;> ring
  have hh : 2*E*Real.sqrt R / Q ≤ 6*E/Real.sqrt R := by
    apply (div_le_div_iff₀ qp sr).2
    rw [mul_assoc (2*E),Real.mul_self_sqrt rp.le]
    have h := mul_le_mul_of_nonneg_left rl (show 0≤2*E by positivity)
    nlinarith only [h]
  have cost : 2*(K+1)*Real.rpow ((r*m:ℕ):ℝ) a / Q ≤ 6*E/Real.sqrt R :=
    (div_le_div_of_nonneg_right total qp.le).trans hh
  have sqbd : Real.sqrt Q ≤ (5/6:ℝ)*Real.sqrt R := by
    have h : Q≤(5/6:ℝ)^2*R := by linarith
    have s := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by positivity : 0≤(5/6:ℝ)^2),
      Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤5/6)] at s
    exact s
  have recip : (6/5:ℝ)/Real.sqrt R≤1/Real.sqrt Q := by
    apply (div_le_div_iff₀ sr sq).2
    nlinarith only [sqbd]
  have reserve : 30*E*(1-1/Real.sqrt Q)+6*E/Real.sqrt R≤30*E*(1-1/Real.sqrt R) := by
    have h : 36*E/Real.sqrt R ≤ 30*E/Real.sqrt Q := by
      convert mul_le_mul_of_nonneg_left recip (show 0≤30*E by positivity) using 1 <;> ring
    have le := add_le_add (sub_le_sub_left h (30*E)) (le_refl (6*E/Real.sqrt R))
    convert le using 1 <;> ring
  change (30*(K+1))*Real.rpow (m:ℝ) a*(1-1/Real.sqrt Q) + _ ≤
        (30*(K+1))*Real.rpow (m:ℝ) a*(1-1/Real.sqrt R)
  rw [show 30*(K+1)*Real.rpow (m:ℝ) a=30*E by dsimp [E]; ring]
  exact (add_le_add le_rfl cost).trans reserve

end
end Vale.CompanionSmall
