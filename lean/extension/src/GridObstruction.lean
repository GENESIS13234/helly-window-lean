import CompensatedGridEnergy
import CompanionTargets
namespace Vale.CompanionSmall
open Finset MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

def gridMultiplicity {n r d q:ℕ} (site:Fin n→Grid d q) (colour:Fin n→Fin r)
    (a:Fin r) (x:Grid d q) : ℕ :=
  ((univ:Finset (Fin n)).filter (fun i=> colour i=a ∧ site i=x)).card

theorem grid_multiplicity_sum {n r d q:ℕ} (site:Fin n→Grid d q)
    (colour:Fin n→Fin r) (a:Fin r) (H:Set (ED d)) :
    (∑ x, if gridPosition x∈H then gridMultiplicity site colour a x else 0) =
      ((univ:Finset (Fin n)).filter (fun i=>colour i=a ∧ gridPosition (site i)∈H)).card := by
  classical
  let S (x:Grid d q) := (univ:Finset (Fin n)).filter
    (fun i=>colour i=a ∧ site i=x ∧ gridPosition x∈H)
  have hd : (↑(univ:Finset (Grid d q)):Set (Grid d q)).PairwiseDisjoint S := by
    intro x _ y _ hxy
    change Disjoint (S x) (S y)
    rw [disjoint_left]
    intro i hi hj
    exact hxy ((mem_filter.mp hi).2.2.1.symm.trans (mem_filter.mp hj).2.2.1)
  have hu : univ.biUnion S = ((univ:Finset (Fin n)).filter (fun i=>colour i=a ∧ gridPosition (site i)∈H)) := by
    ext i
    simp only [mem_biUnion,mem_univ,true_and,mem_filter,S]
    constructor
    · rintro ⟨x,ha,rfl,hH⟩
      exact ⟨ha,hH⟩
    · intro h
      exact ⟨site i,h.1,rfl,h.2⟩
  have hS (x:Grid d q) : (S x).card = if gridPosition x∈H then gridMultiplicity site colour a x else 0 := by
    by_cases h:gridPosition x∈H <;> simp [S,h,gridMultiplicity]
  rw [← hu,card_biUnion hd]
  simp_rw [hS]

theorem grid_multiplicity_colour_sum {n r d q:ℕ} (site:Fin n→Grid d q)
    (colour:Fin n→Fin r) (a:Fin r) :
    (∑ x, gridMultiplicity site colour a x) =
      ((univ:Finset (Fin n)).filter (fun i=>colour i=a)).card := by
  simpa using (grid_multiplicity_sum site colour a (Set.univ:Set (ED d)))

theorem mem_hits_iff_grid {n r d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) (a:Fin r) (H:Set (ED d)) (i:Fin n) :
    i ∈ hits P colour a H ↔ colour i=a ∧ (P i).val∈H := by
  classical
  simp [hits]

theorem hit_complement_card {n r d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) (a:Fin r) (H:Set (ED d)) :
    (hits P colour a H).card+(hits P colour a Hᶜ).card =
      (univ.filter (fun i=>colour i=a)).card := by
  have hd : Disjoint (hits P colour a H) (hits P colour a Hᶜ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact ((mem_hits_iff_grid P colour a Hᶜ i).mp hj).2 ((mem_hits_iff_grid P colour a H i).mp hi).2
  rw [← card_union_of_disjoint hd]
  congr 1
  ext i
  simp [mem_hits_iff_grid,← and_or_left,or_not]

theorem pair_hits_bound {n r t d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (colour:Fin n→Fin r) {a b:Fin r} (hab:a≠b)
    (H:Set (ED d)) (hH:Convex ℝ H) (hHc:Convex ℝ Hᶜ)
    (success:¬WindowFail Set.univ t P colour)
    (L:ℝ) (hL : ((univ.filter (fun i=>colour i=a)).card:ℝ) +
      ((univ.filter (fun i=>colour i=b)).card:ℝ) - 2*t-2 ≤ L) :
    |((hits P colour a H).card:ℝ)-(hits P colour b H).card|≤L := by
  have hsizeA := colour_size_lower P colour a success
  have hsizeB := colour_size_lower P colour b success
  have hca := cutWrong_lower P colour hab hH hHc success
  have hcb := cutWrong_lower P colour hab.symm hH hHc success
  have h1 := hit_complement_card P colour a H
  have h2 := hit_complement_card P colour b H
  have hd (a b:Fin r) (hne:a≠b) : Disjoint (hits P colour a Hᶜ) (hits P colour b H) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hne (((mem_hits_iff_grid P colour a Hᶜ i).mp hi).1.symm.trans ((mem_hits_iff_grid P colour b H i).mp hj).1)
  unfold cutWrong at hca hcb
  rw [card_union_of_disjoint (hd a b hab)] at hca
  rw [card_union_of_disjoint (hd b a hab.symm)] at hcb
  have ha : (t:ℝ)+1≤(univ.filter (fun i=>colour i=a)).card := by exact_mod_cast hsizeA
  have hb : (t:ℝ)+1≤(univ.filter (fun i=>colour i=b)).card := by exact_mod_cast hsizeB
  have ha' : (t:ℝ)+1≤ (hits P colour a Hᶜ).card+(hits P colour b H).card := by exact_mod_cast hca
  have hb' : (t:ℝ)+1≤ (hits P colour b Hᶜ).card+(hits P colour a H).card := by exact_mod_cast hcb
  have h1' : ((hits P colour a H).card:ℝ)+(hits P colour a Hᶜ).card =
      ((univ.filter (fun i=>colour i=a)).card:ℝ) := by exact_mod_cast h1
  have h2' : ((hits P colour b H).card:ℝ)+(hits P colour b Hᶜ).card =
      ((univ.filter (fun i=>colour i=b)).card:ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem grid_cumulative_eq {n r d q:ℕ} (site:Fin n→Grid d q)
    (colour:Fin n→Fin r) (a b:Fin r) (θ:ED d) (s:ℝ) :
    projectedCumulative (fun x=> (gridMultiplicity site colour a x:ℝ)-
      gridMultiplicity site colour b x) (fun x=>⟪θ,gridPosition x⟫_ℝ) s =
      ((hits (fun i=>⟨gridPosition (site i),Set.mem_univ _⟩) colour a
       {x | ⟪θ,x⟫_ℝ≤s}).card:ℝ) -
      (hits (fun i=>⟨gridPosition (site i),Set.mem_univ _⟩) colour b
       {x | ⟪θ,x⟫_ℝ≤s}).card := by
  let H : Set (ED d) := {x | ⟪θ,x⟫_ℝ ≤ s}
  have hA := grid_multiplicity_sum site colour a H
  have hB := grid_multiplicity_sum site colour b H
  have hA' : (∑ x, if gridPosition x∈H then (gridMultiplicity site colour a x:ℝ) else 0) =
       ((hits (fun i=>⟨gridPosition (site i),Set.mem_univ _⟩) colour a H).card:ℝ) := by
    exact_mod_cast hA
  have hB' : (∑ x, if gridPosition x∈H then (gridMultiplicity site colour b x:ℝ) else 0) =
       ((hits (fun i=>⟨gridPosition (site i),Set.mem_univ _⟩) colour b H).card:ℝ) := by
    exact_mod_cast hB
  unfold projectedCumulative
  simp_rw [sub_mul,sum_sub_distrib]
  have hp (c:Fin r) (x:Grid d q) :
      (gridMultiplicity site colour c x:ℝ)*thresholdStep ⟪θ,gridPosition x⟫_ℝ s =
      if gridPosition x∈H then (gridMultiplicity site colour c x:ℝ) else 0 := by
    by_cases h:⟪θ,gridPosition x⟫_ℝ≤s <;> simp [H,thresholdStep,h]
  simp_rw [hp,hA',hB']
  rfl

theorem grid_pair_energy {d:ℕ} (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ {n r t q:ℕ},0<q → ∀ site:Fin n→Grid d q,
      ∀ colour:Fin n→Fin r,
      (¬WindowFail Set.univ t (fun i=>⟨gridPosition (site i),Set.mem_univ _⟩) colour) →
      ∀ {a b:Fin r},a≠b → ∀ s:ℝ,0≤s →
      ((univ.filter (fun i=>colour i=a)).card:ℝ)≤t+4*s →
      ((univ.filter (fun i=>colour i=b)).card:ℝ)≤t+4*s →
      ∑ x,((gridMultiplicity site colour a x:ℝ)-gridMultiplicity site colour b x)^2 ≤ C*q*s^2 := by
  obtain ⟨C,hC,henergy⟩ := grid_halfspace_energy d hd
  refine ⟨64*C,by positivity,?_⟩
  intro n r t q hq site colour success a b hab s hs ha hb
  let P : Fin n→↥(Set.univ:Set (ED d)) := fun i=>⟨gridPosition (site i),Set.mem_univ _⟩
  let w : Grid d q→ℝ := fun x => (gridMultiplicity site colour a x:ℝ)-gridMultiplicity site colour b x
  have hL : ((univ.filter (fun i=>colour i=a)).card:ℝ)+
      ((univ.filter (fun i=>colour i=b)).card:ℝ)-2*t-2≤8*s := by linarith
  have hmass : |∑ x,w x|≤8*s := by
    dsimp [w]
    rw [sum_sub_distrib]
    have hA : ∑ x,(gridMultiplicity site colour a x:ℝ) =
        ((univ.filter (fun i=>colour i=a)).card:ℝ) := by exact_mod_cast grid_multiplicity_colour_sum site colour a
    have hB : ∑ x,(gridMultiplicity site colour b x:ℝ) =
        ((univ.filter (fun i=>colour i=b)).card:ℝ) := by exact_mod_cast grid_multiplicity_colour_sum site colour b
    rw [hA,hB]
    simpa [hits] using pair_hits_bound P colour hab Set.univ convex_univ
        (by simpa only [Set.compl_univ] using (convex_empty : Convex ℝ (∅ : Set (ED d)))) success (8*s) hL
  have hcap : ∀ θ:ED d, ‖θ‖≤1 → ∀ u:ℝ,
      |projectedCumulative w (fun x=>⟪θ,gridPosition x⟫_ℝ) u|≤8*s := by
    intro θ _ u
    let H : Set (ED d) := {x|⟪θ,x⟫_ℝ≤u}
    have hH : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change ⟪θ,x⟫_ℝ≤u at hx
      change ⟪θ,y⟫_ℝ≤u at hy
      change ⟪θ,a • x+b • y⟫_ℝ≤u
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact (convex_Iic (𝕜:=ℝ) u) hx hy ha hb hab
    have hHc : Convex ℝ Hᶜ := by
      intro x hx y hy a b ha hb hab
      have hx' : u<⟪θ,x⟫_ℝ := lt_of_not_ge hx
      have hy' : u<⟪θ,y⟫_ℝ := lt_of_not_ge hy
      change ¬⟪θ,a • x+b • y⟫_ℝ≤u
      rw [not_le,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact (convex_Ioi (𝕜:=ℝ) u) hx' hy' ha hb hab
    dsimp [w]
    rw [grid_cumulative_eq site colour a b θ u]
    exact pair_hits_bound P colour hab H hH hHc success (8*s) hL
  have h := henergy q hq w (8*s) (by positivity) hmass hcap
  calc
    _ ≤ _ := h
    _ = _ := by ring

theorem grid_subset_capacity {n r d q:ℕ} (site:Fin n→Grid d q)
    (colour:Fin n→Fin r) (G:Finset (Fin r)) (x:Grid d q) :
    ∑ a∈G, gridMultiplicity site colour a x ≤
      (univ.filter (fun i=>site i=x)).card := by
  classical
  let S (a:Fin r) := (univ:Finset (Fin n)).filter (fun i=>colour i=a ∧ site i=x)
  have hd : (↑G:Set (Fin r)).PairwiseDisjoint S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hab ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.1)
  change ∑ a∈G,(S a).card ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro i hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩

theorem colour_card_sum {n r:ℕ} (colour:Fin n→Fin r) :
    ∑ a,(univ.filter (fun i=>colour i=a)).card = n := by
  classical
  let S (a:Fin r) := (univ:Finset (Fin n)).filter (fun i=>colour i=a)
  have hd : (↑(univ:Finset (Fin r)):Set (Fin r)).PairwiseDisjoint S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hab ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hu : univ.biUnion S=univ := by ext i; simp [S]
  change ∑ a,(S a).card=n
  rw [← card_biUnion hd,hu,card_univ,Fintype.card_fin]

/-- Finite grid obstruction with the exact quantitative precondition
C_d q s² < 2(t+1)/3; n,r,t and q are integers, and s=n/r-t. -/
theorem grid_obstruction_finite (d:ℕ) (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ n r t q:ℕ,2≤r → 0<q → 4*n≤q^d*r →
      let s := (n:ℝ)/r-t
      0<s → C*q*s^2 < (2:ℝ)/3*((t:ℝ)+1) →
      ∃ P:Fin n→↥(Set.univ:Set (ED d)),∀ colour:Fin n→Fin r,WindowFail Set.univ t P colour := by
  obtain ⟨C,hC,hpair⟩ := grid_pair_energy hd
  refine ⟨C,hC,?_⟩
  intro n r t q hr hq hcap s hs hsmall
  classical
  obtain ⟨f,hf⟩ := grid_capacity_allocation hr hcap
  let equiv : Grid d q ≃ Fin (q^d) := Fintype.equivFinOfCardEq (by simp [Grid])
  let site : Fin n→Grid d q := equiv.symm ∘ f
  have hsite (x:Grid d q) : 2*(univ.filter (fun i=>site i=x)).card≤r := by
    have heq : (univ.filter (fun i=>site i=x)) = univ.filter (fun i=>f i=equiv x) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,site,Function.comp_apply]
      exact equiv.symm_apply_eq
    rw [heq]
    exact hf (equiv x)
  let P : Fin n→↥(Set.univ:Set (ED d)) := fun i=>⟨gridPosition (site i),Set.mem_univ _⟩
  refine ⟨P,?_⟩
  intro colour
  by_contra success
  let M (a:Fin r) := (univ.filter (fun i=>colour i=a)).card
  let G := univ.filter (fun a:Fin r=>(M a:ℝ)≤t+4*s)
  have hsize (a:Fin r) : t+1≤M a := colour_size_lower P colour a success
  have hbudget : ∑ a:Fin r,((M a:ℝ)-(t:ℝ))≤(r:ℝ)*s := by
    rw [sum_sub_distrib]
    have hM : (∑ a:Fin r,(M a:ℝ))=(n:ℝ) := by exact_mod_cast colour_card_sum colour
    rw [hM]
    simp
    have hrpos : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    dsimp [s]
    field_simp
    linarith
  have hbad := large_colour_count M (r:ℝ) s t hs hsize hbudget
  have hG : 3*(r:ℝ)≤4*(G.card:ℝ) := by
    have hG' : Gᶜ = (univ.filter (fun i:Fin r=>(t:ℝ)+4*s<(M i:ℝ))) := by
      ext a
      simp [G,not_le]
    rw [← hG',card_compl,Fintype.card_fin] at hbad
    have hGsub : G.card≤r := by simpa using G.card_le_univ
    rw [Nat.cast_sub hGsub] at hbad
    linarith
  let v : G → Grid d q→ℕ := fun a=>gridMultiplicity site colour a.val
  have hcard : (Fintype.card G:ℝ)=G.card := by simp
  have hnempty : Nonempty G := by
    apply Fintype.card_pos_iff.mp
    have hrr : (2:ℝ)≤r := by exact_mod_cast hr
    rw [Fintype.card_coe]
    by_contra! h
    have hz:G.card=0 := by omega
    rw [hz,Nat.cast_zero] at hG
    linarith
  letI := hnempty
  have hmean := grid_mean_of_capacity v (r:ℝ) (by rw [hcard];exact hG)
     (fun x=>by
      have h := grid_subset_capacity site colour G x
      have h' : (∑ a:G,v a x)≤(univ.filter (fun i=>site i=x)).card := by
        change (∑ a:G,gridMultiplicity site colour a.val x)≤_
        rw [← sum_attach G (fun a=>gridMultiplicity site colour a x)] at h
        exact h
      have hc := hsite x
      exact_mod_cast (show 2*(∑ a:G,v a x)≤r by omega))
  have hsz (i:G) : t+1≤∑ x,v i x := by
    change t+1≤∑ x,gridMultiplicity site colour i.val x
    rw [grid_multiplicity_colour_sum]
    exact hsize i.val
  apply grid_energy_contradiction v t (C*q*s^2) hmean hsz hsmall
  intro i j
  by_cases hij:i=j
  · subst j
    simp [v]
    positivity
  · have hab : i.val≠j.val := fun h=>hij (Subtype.ext h)
    exact hpair hq site colour success hab s hs.le (mem_filter.mp i.prop).2 (mem_filter.mp j.prop).2

theorem transfer_grid_failure {n r t d:ℕ} (P:Fin n→↥(Set.univ:Set (ED d)))
    (hfail:∀ c:Fin n→Fin r,WindowFail Set.univ t P c) :
    ∃ Q:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)), ∀ c:Fin n→Fin r,
      WindowFail Set.univ t Q c := by
  let e : ED d ≃ₗ[ℝ] Vale.Companion.Point d := WithLp.linearEquiv 2 ℝ _
  let Q : Fin n→↥(Set.univ:Set (Vale.Companion.Point d)) := fun j=>⟨e (P j).val,Set.mem_univ _⟩
  refine ⟨Q,?_⟩
  intro c
  obtain ⟨D,hD,hnot⟩ := hfail c
  refine ⟨D,hD,?_⟩
  rintro ⟨x,hx,hall⟩
  apply hnot
  refine ⟨e.symm x,Set.mem_univ _,?_⟩
  intro a
  have hset : e.symm '' {y | ∃ j, j∉D ∧ c j=a ∧ (Q j).val=y} =
      {y | ∃ j, j∉D ∧ c j=a ∧ (P j).val=y} := by
    ext y
    constructor
    · rintro ⟨z,⟨j,hj,hc,rfl⟩,rfl⟩
      exact ⟨j,hj,hc,by simp [Q]⟩
    · rintro ⟨j,hj,hc,rfl⟩
      exact ⟨(Q j).val,⟨j,hj,hc,rfl⟩,by simp [Q]⟩
  have hh : e.symm x∈ e.symm.toLinearMap '' convexHull ℝ
      {y | ∃ j,j∉D ∧ c j=a ∧ (Q j).val=y} := ⟨x,hall a,rfl⟩
  rw [LinearMap.image_convexHull] at hh
  change e.symm x∈convexHull ℝ (e.symm '' {y | ∃ j,j∉D ∧ c j=a ∧ (Q j).val=y}) at hh
  rwa [hset] at hh

/-- Lower side of the existence correction, in the exact manuscript exponent.
No probability or VC estimate is required. Every sample size at or below the
specified excess has an actual obstruction; no rounding to a particular n. -/
theorem existence_correction_lower_obstruction (d:ℕ) (hd:2≤d) :
    ∃ b:ℝ,0<b ∧ ∀ t:ℕ,1≤t → ∀ n r:ℕ,2≤r →
      (n:ℝ)/r-t ≤ b*Real.rpow (t:ℝ) (Vale.Companion.alpha d) →
      ∃ P:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)),∀ c:Fin n→Fin r,
        WindowFail Set.univ t P c := by
  obtain ⟨C,hC,hgrid⟩ := grid_obstruction_finite d (by omega)
  let b := (48*C+1)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b≤1 := by
    dsimp [b]
    rw [← one_div,div_le_iff₀ (by positivity : 0<48*C+1)]
    linarith
  refine ⟨b,hb,?_⟩
  intro t ht n r hr hsmall
  let s := (n:ℝ)/r-t
  let a := Vale.Companion.alpha d
  have ht1:(1:ℝ)≤t := by exact_mod_cast ht
  have ht0:(0:ℝ)<t := by positivity
  have hr0:(0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hd0:(0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hd1:(1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have ha : a≤1 := by
    dsimp [a,Vale.Companion.alpha]
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_cases hs:0<s
  · let T := (t:ℝ)^(1/(d:ℝ))
    have hT : 1≤T := Real.one_le_rpow ht1 (by positivity)
    have hTpow : T^d=(t:ℝ) := by
      dsimp [T]
      rw [← Real.rpow_mul_natCast ht0.le]
      rw [one_div,mul_comm, mul_inv_cancel₀ hd0.ne',Real.rpow_one]
    have hsm : s≤t := by
      change s≤b*(t:ℝ)^a at hsmall
      have hta : (t:ℝ)^a≤t := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 ha
      exact hsmall.trans ((mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hb1).trans hta)
    let q := ⌈8*T⌉₊
    have hqlo : 8*T≤q := Nat.le_ceil _
    have hqhi : (q:ℝ)≤9*T := by
      have h := Nat.ceil_lt_add_one (show 0≤8*T by positivity)
      change (q:ℝ)<8*T+1 at h
      linarith
    have hq : 0<q := by
      have : (0:ℝ)<q := by linarith
      exact_mod_cast this
    have h8d : (8:ℝ)≤8^d := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) (show 1≤d by omega))
    have hcapa : (8:ℝ)*t ≤ (q:ℝ)^d := by
      have h := pow_le_pow_left₀ (show 0≤8*T by positivity) hqlo d
      rw [mul_pow,hTpow] at h
      exact (mul_le_mul_of_nonneg_right h8d ht0.le).trans h
    have hm : (n:ℝ)≤2*t*r := by
      dsimp [s] at hsm
      exact (div_le_iff₀ hr0).mp (by linarith)
    have hcapacity : 4*n≤q^d*r := by
      have h := mul_le_mul_of_nonneg_right hcapa hr0.le
      exact_mod_cast (show (4:ℝ)*n≤(q:ℝ)^d*r by linarith)
    have hs2 : s^2≤(b*(t:ℝ)^a)^2 := by
      exact (sq_le_sq₀ hs.le (by positivity)).mpr hsmall
    have hscale : T*((t:ℝ)^a)^2=(t:ℝ) := by
      dsimp [T]
      rw [← Real.rpow_mul_natCast ht0.le, ← Real.rpow_add ht0]
      have hexp : 1/(d:ℝ)+a*(2:ℕ) = 1 := by
        dsimp [a,Vale.Companion.alpha]
        field_simp
        ring
      rw [hexp,Real.rpow_one]
    have hbC : 9*C*b^2 < (2:ℝ)/3 := by
      have he : (48*C+1)*b=1 := by
        dsimp [b]; field_simp
      have h := mul_le_mul_of_nonneg_left hb1 (show 0≤C*b by positivity)
      have hh : C*b^2≤C*b := by nlinarith
      nlinarith [he]
    have hsfinal : C*q*s^2 < (2:ℝ)/3*((t:ℝ)+1) := by
      calc
        _ ≤ C*q*(b*(t:ℝ)^a)^2 := mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ ≤ C*(9*T)*(b*(t:ℝ)^a)^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqhi hC.le) (by positivity)
        _ = 9*C*b^2*(T*((t:ℝ)^a)^2) := by ring
        _ = 9*C*b^2*t := by rw [hscale]
        _ < _ := by nlinarith [mul_lt_mul_of_pos_right hbC ht0]
    obtain ⟨P,hP⟩ := hgrid n r t q hr hq hcapacity hs hsfinal
    exact transfer_grid_failure P hP
  · let P : Fin n→↥(Set.univ:Set (Vale.Companion.Point d)) := fun _=>⟨0,Set.mem_univ _⟩
    refine ⟨P,?_⟩
    intro c
    by_contra hsuccess
    have h := successful_size_lower P c hsuccess
    have h' : ((r:ℝ)*((t:ℝ)+1))≤n := by exact_mod_cast h
    have h'' : (n:ℝ)≤t*r := (div_le_iff₀ hr0).mp (by dsimp [s] at hs; linarith)
    nlinarith

/-- Exact lower inequality for the manuscript's least successful sample
size, whenever such a size exists. -/
theorem existence_correction_lower (d:ℕ) (hd:2≤d) :
    ∃ b:ℝ, 0<b ∧ ∀ t:ℕ, 1≤t → ∀ r n:ℕ,2≤r →
      Vale.Companion.ExistsQuantile d r t n →
      b*(r:ℝ)*Real.rpow (t:ℝ) (Vale.Companion.alpha d) ≤ (n:ℝ)-(r:ℝ)*t := by
  obtain ⟨b,hb,hob⟩ := existence_correction_lower_obstruction d hd
  refine ⟨b,hb,?_⟩
  intro t ht r n hr hquant
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  by_contra! hsmall
  have hh : (n:ℝ)/r-t ≤ b*Real.rpow (t:ℝ) (Vale.Companion.alpha d) := by
    have h : (n:ℝ)≤(t+b*Real.rpow (t:ℝ) (Vale.Companion.alpha d))*r := by linarith
    have h' := (div_le_iff₀ hr').2 h
    linarith
  obtain ⟨P,hP⟩ := hob t ht n r hr hh
  obtain ⟨c,hc⟩ := hquant.1.2 P
  exact hc (hP c)

end
end Vale.CompanionSmall
