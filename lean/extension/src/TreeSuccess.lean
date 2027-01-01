import LocalNoise
namespace Vale.CompanionSmall
open Finset Vale.WindowLog Vale.CompanionLarge Vale.CompanionPacking
open scoped Classical
noncomputable section

def smallNoise (d:ℕ) (B m z:ℝ) : ℝ :=
  B*Real.sqrt m/Real.rpow z (1/(2*(d:ℝ)))

/-- Finite threshold tests are the actual strict halfspace traces whose
mean exceeds the permitted error. Smaller ones need no test. At one-colour
leaves the integer threshold is automatic, including equality at the ceil. -/
theorem tree_pointwise_success {d n r t:ℕ} {Q C B z:ℝ}
    (oracle:UniformBiasedTraceMass d Q C B)
    (hC:0≤C) (hB:0≤B) (hz:1≤z) (hr:0<r)
    (P:Fin n→↥(Set.univ:Set (Vale.Companion.Point d)))
    (hm:0<(n:ℝ)/r)
    (localScale:Q*z≤((n:ℝ)/r)/2)
    (population:40*smallNoise d B ((n:ℝ)/r) z≤(n:ℝ)/r)
    (margin:(t:ℝ)<(n:ℝ)/r-((d:ℝ)+1)*20*smallNoise d B ((n:ℝ)/r) z) :
    let p := uniformAvg (fun w:Fin n→Fin r=>if ¬WindowFail Set.univ t P w then (1:ℝ) else 0)
    0<p ∧ -Real.log p≤2*C*z*(r:ℝ) := by
  classical
  dsimp only
  let m := (n:ℝ)/r
  let A := smallNoise d B m z
  let ε := 20*A
  let γ := Real.exp (-C*z)
  let F := halfspaceFamily (fun j=>(P j).val)
  let I := ↥(F.filter (fun T=>ε<(T.card:ℝ)/r))
  let root (i:I) : Finset (Fin n) := i.val
  let μ (i:I) : ℝ := ((root i).card:ℝ)/r
  let k (i:I) : ℕ := ⌈μ i-ε⌉₊-1
  let p := uniformAvg (fun w:Fin n→Fin r=>if ¬WindowFail Set.univ t P w then (1:ℝ) else 0)
  have hA:0≤A :=
    div_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.rpow_nonneg (by linarith : 0≤z) _)
  have hε:0≤ε := by positivity
  have hscale:40*A≤m := population
  have big:ε<m := by dsimp [ε]; dsimp [m] at hscale; linarith
  have full : (univ:Finset (Fin n))∈F.filter (fun T=>ε<(T.card:ℝ)/r) := by
    refine mem_filter.mpr ⟨full_halfspace _,?_⟩
    simpa [m] using big
  let i₀ : I := ⟨univ,full⟩
  have hroot (i:I) : root i∈F := (mem_filter.mp i.property).1
  have μbig (i:I) : ε<μ i := (mem_filter.mp i.property).2
  have μ0:μ i₀=m := by simp [μ,root,i₀,m]
  have γp:0<γ := Real.exp_pos _
  have γ1:γ≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hC (show 0≤z by linarith)])
  obtain ⟨tree,htree,bal⟩ := balancedTree 1 (by omega) r (by omega)
  have err (i:I) : |((root i).card:ℝ)-(tree.colours:ℝ)*μ i|≤20*A*Real.sqrt tree.colours := by
    rw [htree, show (r:ℝ)*μ i=(root i).card by dsimp [μ]; field_simp]
    simp
    positivity
  have noise (l:ℕ) (hl:1≤l) (T:I→Finset (Fin n))
      (hs:SharedRestriction root T) (plo:m*(l:ℝ)/2≤((T i₀).card:ℝ))
      (phi:((T i₀).card:ℝ)≤2*m*(l:ℝ)) (q:ℕ) (hq:q≤l) :
      let p := (q:ℝ)/l
      γ ≤ ∑ w:Fin n→Bool, if ∀ i, |∑ j∈T i,zcoin p (w j)|≤2*A*Real.sqrt l
        then iid p w else 0 :=
    uniform_tree_noise hB hm hz localScale oracle (fun j=>(P j).val) i₀ root rfl hroot l hl T hs plo phi q hq
  have terminal (l:ℕ) (hl:1≤l) (hl2:l<2*1) (_:l≤r)
      (T:I→Finset (Fin n)) (_:SharedRestriction root T)
      (he:∀ i, |((T i).card:ℝ)-(l:ℝ)*μ i|≤20*A*Real.sqrt l) :
      γ≤satMass (Fin l) T k := by
    have eq:l=1 := by omega
    subst l
    have good (w:Fin n→Fin 1) : Sat T k w := by
      intro i a
      have e : (T i).filter (fun j=>w j=a)=T i := by simp [Subsingleton.elim (w _) a]
      rw [e]
      have hi := he i
      simp only [Nat.cast_one,one_mul,Real.sqrt_one,mul_one] at hi
      have x : μ i-ε≤(T i).card := by dsimp [ε]; linarith [abs_le.mp hi]
      have floor : ⌈μ i-ε⌉₊≤(T i).card := Nat.ceil_le.mpr x
      have pos : 0<⌈μ i-ε⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr (μbig i))
      dsimp [k]
      omega
    have mass:satMass (Fin 1) T k=1 := by
      unfold satMass uniformAvg
      simp [good]
    exact mass.symm ▸ γ1
  have ht := scaled_tests_branch root i₀ μ k r μ0 hm hA (by omega:0<1)
    (by simpa using hscale) γ γp.le noise terminal tree bal htree.le root (sharedRestriction_root root) err
  rw [htree] at ht
  have sufficient (w:Fin n→Fin r) (hw:Sat root k w) : ¬WindowFail Set.univ t P w := by
    apply affine_balance_success P w ε hr hε
    · have h := margin
      change (t:ℝ)<m-((d:ℝ)+1)*20*A at h
      have deq : Module.finrank ℝ (Vale.Companion.Point d)=d := by simp [Vale.Companion.Point,Module.finrank_fintype_fun_eq_card]
      rw [deq]
      dsimp [ε]
      linarith only [h]
    · intro a g b
      let H := univ.filter (fun j=>b<g (P j).val)
      have hH:H∈F := (mem_halfspaceFamily _ _).mpr ⟨g,b,fun j=>by simp [H]⟩
      by_cases small : ((H.card:ℝ)/r)≤ε
      · change ((H.card:ℝ)/r)-ε≤_
        exact (sub_nonpos.mpr small).trans (by positivity)
      · let i : I := ⟨H,mem_filter.mpr ⟨hH,lt_of_not_ge small⟩⟩
        have hc := hw i a
        have ceilpos : 0<⌈μ i-ε⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr (μbig i))
        have ceil_le : ⌈μ i-ε⌉₊≤((root i).filter (fun j=>w j=a)).card := by
          change ⌈μ i-ε⌉₊-1<((root i).filter (fun j=>w j=a)).card at hc
          omega
        have goal := (Nat.le_ceil (μ i-ε)).trans (Nat.cast_le.mpr ceil_le)
        have eq : ((root i).filter (fun j=>w j=a)) =
            univ.filter (fun j=>w j=a ∧ b<g (P j).val) := by
          ext j; simp [root,i,H,and_comm]
        rw [eq] at goal
        exact goal
  have success : satMass (Fin r) root k≤p := by
    unfold satMass uniformAvg p
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro w _
    by_cases H:Sat root k w
    · simp [H,sufficient w H]
    · by_cases J:WindowFail Set.univ t P w <;> simp [H,J]
  have lower := ht.trans success
  have pp : 0<p := (pow_pos γp _).trans_le lower
  have logs := Real.log_le_log (pow_pos γp tree.nodes) lower
  rw [Real.log_pow,show Real.log γ = -C*z by dsimp [γ]; rw [Real.log_exp]] at logs
  have nb := Tree.leaf_budget bal
  have nodes := Tree.nodes_eq tree
  have nd : (tree.nodes:ℝ)≤2*(r:ℝ) := by exact_mod_cast (show tree.nodes≤2*r by omega)
  have hmul := mul_le_mul_of_nonneg_right nd (mul_nonneg hC (show 0≤z by linarith))
  exact ⟨pp, by nlinarith only [logs,hmul]⟩

end
end Vale.CompanionSmall
