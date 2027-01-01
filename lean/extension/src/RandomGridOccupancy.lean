import RandomOccupancy
namespace Vale.CompanionSmall
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

abbrev CellIndex (d q:ℕ) := Fin d→Fin q

noncomputable def pointCubeMeasure (d:ℕ) : Measure (Vale.Companion.Point d) :=
  Measure.pi (fun _:Fin d=>(volume:Measure ℝ).restrict (Set.Icc 0 1))

instance pointCubeMeasure_probability (d:ℕ) : IsProbabilityMeasure (pointCubeMeasure d) := by
  letI : IsProbabilityMeasure ((volume:Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by
    rw [Measure.restrict_apply_univ,Real.volume_Icc]; norm_num⟩
  unfold pointCubeMeasure
  infer_instance

theorem cube_placement_product (d n:ℕ) :
    Vale.Companion.cubePlacementMeasure d n = Measure.pi (fun _:Fin n=>pointCubeMeasure d) := by
  have eq : {P : Fin n → Vale.Companion.Point d | ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  rw [Vale.Companion.cubePlacementMeasure,eq,volume_pi,Measure.restrict_pi_pi]
  unfold pointCubeMeasure
  congr 1
  funext i
  rw [volume_pi,Measure.restrict_pi_pi]

def middleBox {d q:ℕ} (a:CellIndex d q) : Set (Vale.Companion.Point d) :=
  Set.pi Set.univ (fun k => Set.Icc (((a k).val+1/4:ℝ)/q) (((a k).val+3/4:ℝ)/q))

theorem middleBox_measurable {d q:ℕ} (a:CellIndex d q) :
    MeasurableSet (middleBox a) := MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

theorem middleBox_disjoint {d q:ℕ} (hq:0<q) :
    Pairwise (fun a b:CellIndex d q=>Disjoint (middleBox a) (middleBox b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨k,hk⟩ : ∃ k,a k≠b k := by
    by_contra! h;exact hab (funext h)
  have ha := hy k (Set.mem_univ k)
  have hb := hz k (Set.mem_univ k)
  change ((a k).val+1/4:ℝ)/q≤y k ∧ y k≤((a k).val+3/4:ℝ)/q at ha
  change ((b k).val+1/4:ℝ)/q≤y k ∧ y k≤((b k).val+3/4:ℝ)/q at hb
  have hq':(0:ℝ)<q := by exact_mod_cast hq
  have hne : (a k).val≠(b k).val := fun h=>hk (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 : ((a k).val:ℝ)+1≤(b k).val := by exact_mod_cast h
    have h2 := (le_div_iff₀ hq').mp ha.2
    have h3 := (div_le_iff₀ hq').mp hb.1
    linarith
  · have h1 : ((b k).val:ℝ)+1≤(a k).val := by exact_mod_cast h
    have h2 := (le_div_iff₀ hq').mp hb.2
    have h3 := (div_le_iff₀ hq').mp ha.1
    linarith

theorem middleBox_mass {d q:ℕ} (hq:0<q) (a:CellIndex d q) :
    (pointCubeMeasure d).real (middleBox a) = (1/(2*(q:ℝ)))^d := by
  have hq':(0:ℝ)<q := by exact_mod_cast hq
  unfold pointCubeMeasure middleBox Measure.real
  rw [Measure.pi_pi]
  have hcoord (k:Fin d) :
      (volume:Measure ℝ).restrict (Set.Icc 0 1)
        (Set.Icc (((a k).val+1/4:ℝ)/q) (((a k).val+3/4:ℝ)/q))
        = ENNReal.ofReal (1/(2*(q:ℝ))) := by
    rw [Measure.restrict_apply measurableSet_Icc]
    have hsub : Set.Icc (((a k).val+1/4:ℝ)/q) (((a k).val+3/4:ℝ)/q) ⊆ Set.Icc 0 1 := by
      apply Set.Icc_subset_Icc
      · positivity
      · rw [div_le_iff₀ hq',one_mul]
        have h : ((a k).val:ℝ)+1≤q := by exact_mod_cast (a k).isLt
        linarith
    rw [Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    congr 1
    ring
  simp_rw [hcoord]
  simp [ENNReal.toReal_ofReal (show 0≤1/(2*(q:ℝ)) by positivity)]

theorem middleBox_union_mass {d q:ℕ} (hq:0<q) (A:Finset (CellIndex d q)) :
    (pointCubeMeasure d).real (⋃ a∈A,middleBox a) = (A.card:ℝ)*(1/(2*(q:ℝ)))^d := by
  rw [measureReal_biUnion_finset (fun a _ b _ hne=>middleBox_disjoint hq hne)
      (fun a _=>middleBox_measurable a)]
  simp [middleBox_mass hq,nsmul_eq_mul]

theorem middleBox_union_count {d q n:ℕ} (hq:0<q)
    (A:Finset (CellIndex d q)) (x:Fin n→Vale.Companion.Point d) :
    (univ.filter (fun i=>x i∈⋃ a∈A,middleBox a)).card =
      ∑ a∈A,(univ.filter (fun i=>x i∈middleBox a)).card := by
  classical
  let S (a:CellIndex d q) := univ.filter (fun i:Fin n=>x i∈middleBox a)
  have hd : Set.PairwiseDisjoint (↑A:Set (CellIndex d q)) S := by
    intro a _ b _ hne
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Set.disjoint_left.mp (middleBox_disjoint hq hne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hu : univ.filter (fun i=>x i∈⋃ a∈A,middleBox a)=A.biUnion S := by
    ext i
    simp [S]
  rw [hu,card_biUnion hd]

/-- At least half the cells have occupancy at least
p₀ n/(2 q^d), where p₀=2^(-d-1), except on an event of probability
at most 2^(q^d) exp(−p₀² n/8). Exact frozen iid cube measure. -/
theorem grid_occupancy_high_prob (d q n:ℕ) (hq:0<q) (hn:0<n) :
    let p₀ := 1/(2:ℝ)^(d+1)
    let v := p₀*n/(2*(q:ℝ)^d)
    (Vale.Companion.cubePlacementMeasure d n).real
      {x | ((univ.filter (fun a:CellIndex d q=>
        v≤((univ.filter (fun i=>x i∈middleBox a)).card:ℝ))).card:ℝ)<(q:ℝ)^d/2}
      ≤ (2:ℝ)^(q^d)*Real.exp (-(p₀^2)*(n:ℝ)/8) := by
  classical
  intro p₀ v
  let Q := (q:ℝ)^d
  have hq':(0:ℝ)<q := by exact_mod_cast hq
  have hQ:0<Q := by dsimp [Q];positivity
  have hp₀:0<p₀ := by dsimp [p₀];positivity
  let ν := Vale.Companion.cubePlacementMeasure d n
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d) := cube_placement_product d n
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  let B (A:Finset (CellIndex d q)) := ⋃ a∈A,middleBox a
  let E (A:Finset (CellIndex d q)) : Set (Fin n→Vale.Companion.Point d) :=
    {x| ((univ.filter (fun i=>x i∈B A)).card:ℝ)≤p₀*n/2}
  let Aset := univ.filter (fun A:Finset (CellIndex d q)=> Q/2 ≤ (A.card:ℝ))
  have hmass (A:Finset (CellIndex d q)) (hA:A∈Aset): p₀≤(pointCubeMeasure d).real (B A) := by
    have h := (mem_filter.mp hA).2
    rw [middleBox_union_mass hq]
    change p₀≤(A.card:ℝ)*(1/(2*(q:ℝ)))^d
    have he : Q/2*(1/(2*(q:ℝ)))^d=p₀ := by
      dsimp [Q,p₀]
      rw [div_pow,one_pow,mul_pow,pow_succ]
      field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have htail (A:Finset (CellIndex d q)) (hA:A∈Aset):
      ν.real (E A)≤Real.exp (-(p₀^2)*(n:ℝ)/8) := by
    rw [hν]
    exact iid_count_lower_tail (pointCubeMeasure d) (B A)
      (A.measurableSet_biUnion (fun a _=>middleBox_measurable a)) n hn p₀ hp₀ (hmass A hA)
  have hsub : {x:Fin n→Vale.Companion.Point d | ((univ.filter (fun a:CellIndex d q=>
      v≤((univ.filter (fun i=>x i∈middleBox a)).card:ℝ))).card:ℝ)<Q/2}⊆
      ⋃ A∈Aset,E A := by
    intro x hx
    let good := univ.filter (fun a:CellIndex d q=>v≤((univ.filter (fun i=>x i∈middleBox a)).card:ℝ))
    let bad := goodᶜ
    change (good.card:ℝ)<Q/2 at hx
    have hc : (Fintype.card (CellIndex d q):ℝ)=Q := by simp [CellIndex,Q]
    have he : (bad.card:ℝ)+(good.card:ℝ)=Q := by
      rw [← hc]
      exact_mod_cast (by simpa [bad,add_comm] using card_add_card_compl good)
    have hb : bad∈Aset := mem_filter.mpr ⟨mem_univ _,by linarith⟩
    apply Set.mem_iUnion.mpr
    refine ⟨bad,Set.mem_iUnion.mpr ⟨hb,?_⟩⟩
    change ((univ.filter (fun i=>x i∈B bad)).card:ℝ)≤p₀*n/2
    rw [middleBox_union_count hq]
    push_cast
    have hN:(bad.card:ℝ)≤Q := by rw [←hc]; exact_mod_cast bad.card_le_univ
    have hv : 0≤v := by dsimp [v];positivity
    calc
      _ ≤ ∑ _a∈bad,v := sum_le_sum (fun a ha=>le_of_lt (not_le.mp (fun h=>
        (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,h⟩))))
      _ = (bad.card:ℝ)*v := by simp [nsmul_eq_mul]
      _ ≤ Q*v := mul_le_mul_of_nonneg_right hN hv
      _ = _ := by dsimp [Q,v];field_simp
  have hcount : (Aset.card:ℝ)≤(2:ℝ)^(q^d) := by
    have h := Aset.card_le_univ
    simp only [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin] at h
    exact_mod_cast h
  change ν.real _≤_
  calc
    _ ≤ ν.real (⋃ A∈Aset,E A) := measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ A∈Aset,ν.real (E A) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A∈Aset,Real.exp (-(p₀^2)*(n:ℝ)/8) := sum_le_sum htail
    _ = (Aset.card:ℝ)*Real.exp (-(p₀^2)*(n:ℝ)/8) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
end
end Vale.CompanionSmall
