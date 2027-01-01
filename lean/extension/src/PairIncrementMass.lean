import CollisionMass
import SignCodeMoment
namespace Vale.CompanionSmall
open Finset
noncomputable section

/-- Combine normalized coordinate code weights into an actual distant
collision of all rounded increment values simultaneously. -/
theorem quantitative_partial_increment_pairs {n:ℕ} (hn:40≤n) {J:Type*} [Fintype J]
    (a:J→Fin n→ℝ) (Δ:J→ℝ) (hΔ:∀ j,0<Δ j)
    (p:J→ℤ→ℝ) (cost:J→(Fin n→Bool)→ℝ)
    (hp:∀ j k,0≤p j k) (hcost:∀ j w,0≤cost j w)
    (hr : ∀ j w, Real.exp (-cost j w) ≤ p j (nearestSymbol (Δ j) (signedSum (a j) w)))
    (hnorm : ∀ j, ∑ k∈(univ:Finset (Fin n→Bool)).image (fun w=>nearestSymbol (Δ j) (signedSum (a j) w)), p j k ≤1)
    (L:ℝ) (hL:0<L) (hLmax:L≤(n:ℝ)*Real.log (21/20))
    (hav : ∑ j, fairAvg (cost j) ≤ L/2) :
    ∃ D:Finset ((Fin n→Bool)×(Fin n→Bool)),
      (2:ℝ)^(2*n)*Real.exp (-L)/8≤(D.card:ℝ) ∧
      ∀ z∈D, n/4<signDist z.1 z.2 ∧
        ∀ j, |signedSum (a j) z.1 - signedSum (a j) z.2|≤Δ j := by
  classical
  let code (w:Fin n→Bool) (j:J) := nearestSymbol (Δ j) (signedSum (a j) w)
  let W (z:J→ℤ) := ∏ j,p j (z j)
  let CLen (w:Fin n→Bool) := ∑ j,cost j w
  let T (j:J) := (univ:Finset (Fin n→Bool)).image (fun w=>code w j)
  have hnon (w) : 0≤CLen w := sum_nonneg (fun j _=>hcost j w)
  have hW (z:J→ℤ) : 0≤W z := prod_nonneg (fun j _=>hp j _)
  have hrel (w:Fin n→Bool) : Real.exp (-CLen w)≤W (code w) := by
    dsimp [CLen,W]
    rw [←sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun j _=>(Real.exp_pos _).le) (fun j _=>hr j w)
  have hsub : (univ:Finset (Fin n→Bool)).image code ⊆ Fintype.piFinset T := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_image_of_mem _ (mem_univ w)
  have hnorm' : ∑ z∈(univ:Finset (Fin n→Bool)).image code,W z≤1 := by
    calc
      _ ≤ ∑ z ∈ Fintype.piFinset T, W z :=
        sum_le_sum_of_subset_of_nonneg hsub (fun z _ _=>hW z)
      _ = ∏ j, ∑ k∈T j,p j k := by
        dsimp [W]
        exact (prod_univ_sum T p).symm
      _ ≤ ∏ _j:J,(1:ℝ) := prod_le_prod₀ (fun j _=>sum_nonneg (fun k _=>hp j k))
        (fun j _=>hnorm j)
      _ = _ := by simp
  have hav' : (∑ w:Fin n→Bool,CLen w)≤L*(2:ℝ)^n/2 := by
    unfold fairAvg at hav
    simp_rw [div_eq_mul_inv] at hav
    rw [←sum_mul,sum_comm,←div_eq_mul_inv] at hav
    have hh := (div_le_iff₀ (show (0:ℝ)<(2:ℝ)^n by positivity)).mp hav
    dsimp [CLen]
    linarith
  let D := (univ:Finset ((Fin n→Bool)×(Fin n→Bool))).filter
    (fun z=>code z.1=code z.2 ∧ n/4<signDist z.1 z.2)
  have hmass := quantitative_code_collision hn code W CLen hnon hW hrel hnorm' L hL hLmax hav'
  refine ⟨D,hmass,?_⟩
  intro z hz
  have H := (mem_filter.mp hz).2
  refine ⟨H.2,?_⟩
  intro j
  exact nearest_symbol_collision (hΔ j) (congrFun H.1 j)

end
end Vale.CompanionSmall
