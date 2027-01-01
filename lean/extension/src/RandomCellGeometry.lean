import RandomCellEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Vale.CompanionSmall
open Finset Set MeasureTheory Metric
open scoped Function InnerProductSpace
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable

def scaledCell {d q:ℕ} (l:ℝ) (a:Grid d q) : Set (ED d) :=
  {y |∀ k:Fin d, l*(a k).val < y k ∧ y k < l*((a k).val+1)}

def scaledMiddle {d q:ℕ} (l:ℝ) (a:Grid d q) : Set (ED d) :=
  {y |∀ k:Fin d, l*((a k).val+1/4) ≤ y k ∧ y k ≤ l*((a k).val+3/4)}

theorem scaledCell_measurable {d q:ℕ} (l:ℝ) (a:Grid d q) : MeasurableSet (scaledCell l a) := by
  have h : scaledCell l a = ⋂ k:Fin d, {y:ED d|l*(a k).val < y k ∧ y k<l*((a k).val+1)} := by
    ext y
    simp [scaledCell]
  rw [h]
  apply MeasurableSet.iInter
  intro k
  exact (measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).measurable).inter
    (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).measurable measurable_const)

theorem scaledCell_disjoint {d q:ℕ} (l:ℝ) (hl:0<l) :
    Pairwise (Disjoint on (scaledCell (d:=d) (q:=q) l)) := by
  intro a b hab
  change Disjoint (scaledCell l a) (scaledCell l b)
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨k,hk⟩ : ∃ k,a k≠b k := by
    by_contra! h; exact hab (funext h)
  have hne : (a k).val≠(b k).val := fun h=>hk (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 : ((a k).val:ℝ)+1≤(b k).val := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    linarith [(hy k).2,(hz k).1]
  · have h1 : ((b k).val:ℝ)+1≤(a k).val := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    linarith [(hz k).2,(hy k).1]

def scaledCellCorner {d q:ℕ} (l:ℝ) (a:Grid d q) : ED d :=
  WithLp.toLp 2 (fun k:Fin d=>l*(a k).val)

theorem scaledCell_subset_ball {d q:ℕ} (l:ℝ) (hl:0≤l) (a:Grid d q) :
    scaledCell l a ⊆ closedBall (scaledCellCorner l a) (l*Real.sqrt d) := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm,EuclideanSpace.norm_eq]
  have he : l*Real.sqrt d=Real.sqrt (l^2*d) := by
    rw [Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq_eq_abs,abs_of_nonneg hl]
  rw [he]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d,l^2 := by
      apply sum_le_sum
      intro k _
      change ‖y k-l*(a k).val‖^2≤l^2
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hy k).1])]
      have h1 : 0≤y k-l*(a k).val := by linarith [(hy k).1]
      have h2 : y k-l*(a k).val≤l := by linarith [(hy k).2]
      nlinarith
    _ = _ := by simp;ring

theorem scaledCell_measure_bound (d:ℕ) :
    ∃ V:ℝ,0<V ∧ ∀ q:ℕ,∀ l:ℝ,0≤l→l≤20→∀ a:Grid d q,
      volume (scaledCell l a)≠⊤ ∧ volume.real (scaledCell l a)≤V := by
  let R := 20*Real.sqrt d
  let V := volume.real (closedBall (0:ED d) R)+1
  refine ⟨V,by dsimp [V];positivity,?_⟩
  intro q l hl hlu a
  have hsub : scaledCell l a⊆closedBall (scaledCellCorner l a) R :=
    (scaledCell_subset_ball l hl a).trans (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hlu (by positivity)))
  have hfin := (isCompact_closedBall (scaledCellCorner l a) R).measure_ne_top (μ:=volume)
  constructor
  · exact ne_top_of_le_ne_top hfin (measure_mono hsub)
  · have h := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Measure.addHaar_closedBall_center] at h
    change volume.real (scaledCell l a)≤volume.real (closedBall (0:ED d) R) at h
    exact h.trans (by dsimp [V];linarith)

theorem scaledMiddle_ball_subset {d q:ℕ} (l:ℝ) (hl:4≤l) (a:Grid d q)
    (x:ED d) (hx:x∈scaledMiddle l a) : ball x 1⊆scaledCell l a := by
  intro y hy k
  have h := PiLp.norm_apply_le (y-x) k
  change ‖y k-x k‖≤‖y-x‖ at h
  have hy' : ‖y-x‖<1 := by simpa [mem_ball,dist_eq_norm] using hy
  have habs : |y k-x k|<1 := by rw [← Real.norm_eq_abs];exact h.trans_lt hy'
  obtain ⟨h1,h2⟩ := abs_lt.mp habs
  obtain ⟨h3,h4⟩ := hx k
  exact ⟨by linarith,by linarith⟩

theorem scaledCell_middle_coefficient {d q:ℕ} (l:ℝ) (hl:4≤l) (a:Grid d q)
    (x:ED d) (hx:x∈scaledMiddle l a) : cellCoefficient (scaledCell l a) x=1 :=
  cellCoefficient_eq_one _ (scaledCell_measurable l a) _ (scaledMiddle_ball_subset l hl a x hx)

theorem scaledCell_outside_coefficient {d q:ℕ} (hd:0<d) (l:ℝ) (hl:0≤l)
    (r:ℝ) (hr:0<r) (hr':r≤1) (a:Grid d q) :
    cellCoefficient (scaledCell l a) (r⁻¹ • outsideAtom d)=0 := by
  apply cellCoefficient_eq_zero _ (scaledCell_measurable l a)
  intro y hy
  let k:Fin d:=⟨0,hd⟩
  have hn := PiLp.norm_apply_le (y-r⁻¹ • outsideAtom d) k
  change ‖y k-r⁻¹*(-1)‖≤_ at hn
  have hpos : 0≤y k := (mul_nonneg hl (by positivity)).trans (hy k).1.le
  have hi : 1≤r⁻¹ := (one_le_inv_iff₀).mpr ⟨hr,hr'⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hn
  linarith

def gridResidue {d q:ℕ} (a:Grid d q) : Fin d→Fin 3 :=
  fun k=>⟨(a k).val%3,Nat.mod_lt _ (by decide)⟩

/-- Equal modulo-three residue cells have disjoint coefficient supports,
not just disjoint interiors. -/
theorem same_residue_coefficient_disjoint {d q:ℕ} (l:ℝ) (hl:2≤l)
    {a b:Grid d q} (hab:a≠b) (hres:gridResidue a=gridResidue b) (x:ED d) :
    cellCoefficient (scaledCell l a) x=0 ∨ cellCoefficient (scaledCell l b) x=0 := by
  by_contra! h
  have hex (a:Grid d q) (h:cellCoefficient (scaledCell l a) x≠0) :
      ∃ y∈scaledCell l a, ‖y-x‖<1 := by
    by_contra! h'
    exact h (cellCoefficient_eq_zero _ (scaledCell_measurable l a) _ h')
  obtain ⟨ya,ha,hay⟩ := hex a h.1
  obtain ⟨yb,hb,hby⟩ := hex b h.2
  obtain ⟨k,hk⟩ : ∃ k,a k≠b k := by
    by_contra! hh; exact hab (funext hh)
  have hmod : (a k).val%3=(b k).val%3 := by
    exact congrArg Fin.val (congrFun hres k)
  have hne : (a k).val≠(b k).val := fun h=>hk (Fin.ext h)
  have hn : |ya k-yb k|<2 := by
    have h1 := PiLp.norm_apply_le (ya-x) k
    have h2 := PiLp.norm_apply_le (yb-x) k
    change ‖ya k-x k‖≤_ at h1
    change ‖yb k-x k‖≤_ at h2
    rw [Real.norm_eq_abs] at h1 h2
    obtain ⟨a1,a2⟩ := abs_lt.mp (h1.trans_lt hay)
    obtain ⟨b1,b2⟩ := abs_lt.mp (h2.trans_lt hby)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hgap : (a k).val+3≤(b k).val := by omega
    have hgap' : ((a k).val:ℝ)+3≤(b k).val := by exact_mod_cast hgap
    have hm := mul_le_mul_of_nonneg_left hgap' (show 0≤l by linarith)
    linarith [(ha k).2,(hb k).1,(abs_lt.mp hn).1]
  · have hgap : (b k).val+3≤(a k).val := by omega
    have hgap' : ((b k).val:ℝ)+3≤(a k).val := by exact_mod_cast hgap
    have hm := mul_le_mul_of_nonneg_left hgap' (show 0≤l by linarith)
    linarith [(hb k).2,(ha k).1,(abs_lt.mp hn).2]

/-- Scale interval exactly matching the manuscript. -/
theorem scaledCell_width {q:ℕ} (hq:0<q) {r:ℝ} (hr:r∈Ioc (1/(20*q:ℝ)) (1/(10*q))) :
    0<r ∧ 10≤1/((q:ℝ)*r) ∧ 1/((q:ℝ)*r)≤20 ∧ r≤1 := by
  have hq':(0:ℝ)<q := by exact_mod_cast hq
  have hrpos : 0<r := (by positivity : 0<1/(20*(q:ℝ))).trans hr.1
  have hq1:(1:ℝ)≤q := by exact_mod_cast hq
  refine ⟨hrpos,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h := (le_div_iff₀ (by positivity : 0<10*(q:ℝ))).mp hr.2
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h := (div_lt_iff₀ (by positivity : 0<20*(q:ℝ))).mp hr.1
    nlinarith
  · have h : 1/(10*(q:ℝ))≤1 := by rw [div_le_iff₀ (by positivity)];linarith
    exact hr.2.trans h

theorem scaled_middle_of_unscaled {d q:ℕ} (hq:0<q) {r:ℝ} (hr:0<r)
    (a:Grid d q) (x:ED d) (hx:x∈scaledMiddle (1/(q:ℝ)) a) :
    r⁻¹ • x∈scaledMiddle (1/((q:ℝ)*r)) a := by
  intro k
  obtain ⟨h1,h2⟩ := hx k
  change (1/(q:ℝ))*((a k).val+1/4)≤x k at h1
  change x k≤(1/(q:ℝ))*((a k).val+3/4) at h2
  change 1/((q:ℝ)*r)*((a k).val+1/4)≤r⁻¹*x k ∧
    r⁻¹*x k≤1/((q:ℝ)*r)*((a k).val+3/4)
  constructor
  · have h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr.le)
    rw [one_div, mul_inv]
    convert h using 1 <;> ring
  · have h := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hr.le)
    rw [one_div,mul_inv]
    convert h using 1 <;> ring

/-- There is a family of coefficients, shared across ALL sign vectors, for
which at least half of the acceptable vectors have the manuscript's
cell energy O_d(qL²). All geometric coefficient properties are exact. -/
theorem random_cell_common_energy (d:ℕ) (hd:0<d) :
    ∃ C:ℝ,0<C ∧ ∀ {I J:Type*} [Fintype I] [Fintype J] (G:Finset J)
      (w:J→I→ℝ) (x:I→ED d) (q:ℕ) (L:ℝ),
      0<q → 0<L → (∀ i k,0≤x i k ∧ x i k≤1) →
      (∀ j∈G,|∑ i,w j i|≤L) →
      (∀ j∈G,∀ θ:ED d,‖θ‖≤1 → ∀ t:ℝ,
        |projectedCumulative (w j) (fun i=>⟪θ,x i⟫_ℝ) t|≤L) →
      ∃ coeff:Grid d q→I→ℝ,
        (∀ a i,0≤coeff a i ∧ coeff a i≤1) ∧
        (∀ a i,x i∈scaledMiddle (1/(q:ℝ)) a → coeff a i=1) ∧
        (∀ a b,a≠b → gridResidue a=gridResidue b → ∀ i,coeff a i=0∨coeff b i=0) ∧
        ((G.filter (fun j=>(∑ a, (∑ i,w j i*coeff a i)^2)≤ C*q*L^2)).card:ℝ)≥(G.card:ℝ)/2 := by
  let k:Fin d:=⟨0,hd⟩
  let e:ED d:=WithLp.toLp 2 (fun i:Fin d => if i=k then (1:ℝ) else 0)
  have he:‖e‖=1 := by
    classical
    rw [EuclideanSpace.norm_eq]
    simp [e]
  obtain ⟨C,hC,hscale⟩ := compensated_common_scale e he
  obtain ⟨V,hV,hVbound⟩ := scaledCell_measure_bound d
  let K := ∫ y:ED d,tentKernel y
  have hK:0<K := tentIntegral_pos
  let R := Real.sqrt (d:ℝ)
  have hR:0<R := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  refine ⟨20*C*R*V/K^2,by positivity,?_⟩
  intro I J _ _ G w x q L hq hL hx hmass hcap
  have hnorm (i:I): ‖x i‖≤R := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : Fin d,(1:ℝ) := by
        apply sum_le_sum
        intro k _
        obtain ⟨h1,h2⟩ := hx i k
        rw [Real.norm_eq_abs,abs_of_nonneg h1]
        nlinarith
      _ = _ := by simp
  let a := 1/(20*(q:ℝ))
  let b := 1/(10*(q:ℝ))
  have ha:0<a := by dsimp [a];positivity
  have hab:b-a=1/(20*(q:ℝ)) := by dsimp [a,b];ring
  have hab':a<b := by linarith
  obtain ⟨r,hr,hcount⟩ := hscale G w x (outsideAtom d) R L a b hR hL ha.le hab'
    (outsideAtom_norm d).le hnorm hmass hcap
  obtain ⟨hrpos,hlow,hhigh,hr1⟩ := scaledCell_width hq hr
  let l := 1/((q:ℝ)*r)
  let S : Grid d q→Set (ED d) := scaledCell l
  let coeff : Grid d q→I→ℝ := fun c i=>cellCoefficient (S c) (r⁻¹ • x i)
  refine ⟨coeff,fun c i=>⟨cellCoefficient_nonneg _ _,cellCoefficient_le_one _ _⟩,
    ?_,?_,?_⟩
  · intro c i hi
    exact scaledCell_middle_coefficient l (by dsimp [l];linarith) c _ (scaled_middle_of_unscaled hq hrpos c (x i) hi)
  · intro c c' hne hres i
    exact same_residue_coefficient_disjoint l (by dsimp [l];linarith) hne hres _
  · apply hcount.trans
    exact_mod_cast (show (G.filter (fun j=>tentQuadratic (compensatedWeight (w j))
      (fun i=>r⁻¹ • compensatedPosition x (outsideAtom d) i)≤C*R*L^2/(b-a))).card≤
      (G.filter (fun j=>(∑ c,(∑ i,w j i*coeff c i)^2)≤20*C*R*V/K^2*q*L^2)).card from by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjG,hjbound⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hjG,?_⟩
      have h := disjoint_cell_energy (compensatedWeight (w j))
        (fun i=>r⁻¹ • compensatedPosition x (outsideAtom d) i) S V hV
        (scaledCell_measurable l)
        (fun c=>(hVbound q l (by dsimp [l];linarith) hhigh c).1)
        (fun c=>(hVbound q l (by dsimp [l];linarith) hhigh c).2)
        (scaledCell_disjoint l (by dsimp [l];positivity))
      have hzero (c:Grid d q):cellCoefficient (S c) (r⁻¹ • outsideAtom d)=0 :=
        scaledCell_outside_coefficient hd l (by dsimp [l];linarith) r hrpos hr1 c
      have hsum (c:Grid d q): (∑ i:Option I,compensatedWeight (w j) i*
        cellCoefficient (S c) (r⁻¹ • compensatedPosition x (outsideAtom d) i))=
        ∑ i,w j i*coeff c i := by
        rw [Fintype.sum_option]
        change -(∑ i,w j i)*cellCoefficient (S c) (r⁻¹ • outsideAtom d)+
          (∑ i,w j i*coeff c i)=_
        simp [hzero]
      simp_rw [hsum] at h
      apply h.trans
      have h' := mul_le_mul_of_nonneg_left hjbound (by positivity : 0≤V/K^2)
      rw [hab] at h'
      calc
        _ ≤ _ := h'
        _ = _ := by rw [one_div,div_inv_eq_mul];ring)

end
end Vale.CompanionSmall
